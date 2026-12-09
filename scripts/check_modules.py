#!/usr/bin/env python3
"""Check the module structure of the blueprint (and optionally of the Lean code).

The blueprint is split into chapter files (blueprint/src/chapters/*.tex), each
declaring one Lean module with

    \\leanmodule{FHW.Some.Module}{FHW.Other.Module, FHW.Third.Module}

The second argument lists the modules imported by this one ("Mathlib only" if
none). Every node (definition, lemma, ...) in a chapter belongs to the
chapter's module.

Blueprint checks (always):
  * every \\uses target exists;
  * the module dependency graph has no cycles, and chapters appear in an order
    compatible with it;
  * the declared imports of each module are exactly the minimal list: the
    modules containing a node that this module uses, minus those already
    imported (transitively) through others in the list.

Lean checks (with --lean), using the FHW/ sources:
  * each \\lean{...} name of a node is declared in the file of the node's
    module (FHW/Some/Module.lean); misplaced names are listed;
  * each module file imports the FHW modules it needs (directly or
    transitively), and no FHW module the blueprint does not need;
  * files that import all of Mathlib are listed (consider narrowing with
    #min_imports).
With --strict, misplaced or missing names and wrong FHW imports are errors;
modules without a file yet (nodes not formalized) are only reported.

Usage:
  python scripts/check_modules.py            # blueprint checks
  python scripts/check_modules.py --write    # fill in the minimal imports
  python scripts/check_modules.py --lean     # also check FHW/*.lean
  python scripts/check_modules.py --graph    # print the module graph
  python scripts/check_modules.py --markdown # module table for README.md
Exit code 1 if a check fails (Lean problems count only with --strict).
"""

from __future__ import annotations

import re
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "blueprint" / "src"
ENV = r"(definition|lemma|theorem|proposition|corollary)"
NODE_RE = re.compile(r"\\begin\{" + ENV + r"\}(.*?)\\end\{\1\}"
                     r"(\s*\\begin\{proof\}(.*?)\\end\{proof\})?", re.S)
MOD_RE = re.compile(r"\\leanmodule\{([^}]*)\}\{([^}]*)\}")
NONE = "Mathlib only"


def split_list(arg: str) -> list[str]:
    return [x.strip() for x in arg.replace("\n", " ").split(",") if x.strip()]


def chapter_files() -> list[Path]:
    content = (SRC / "content.tex").read_text(encoding="utf-8")
    files = []
    for m in re.finditer(r"^\s*\\input\{([^}]*)\}", content, re.M):
        p = SRC / (m.group(1) + ("" if m.group(1).endswith(".tex") else ".tex"))
        files.append(p)
    return files


def parse_blueprint():
    nodes = {}          # label -> dict(module, uses, lean, leanok, file)
    modules = []        # in chapter order
    declared = {}       # module -> declared imports
    for f in chapter_files():
        text = f.read_text(encoding="utf-8")
        mods = MOD_RE.findall(text)
        if not mods:
            if NODE_RE.search(text):
                sys.exit(f"error: {f.relative_to(ROOT)} has nodes but no \\leanmodule")
            continue
        if len(mods) > 1:
            sys.exit(f"error: {f.relative_to(ROOT)} declares several modules")
        mod, imps = mods[0]
        if mod in declared:
            sys.exit(f"error: module {mod} declared twice")
        modules.append(mod)
        declared[mod] = [] if imps.strip() in (NONE, "IMPORTS", "") else split_list(imps)
        for m in NODE_RE.finditer(text):
            body, proof = m.group(2), m.group(4) or ""
            lab = re.search(r"\\label\{([^}]*)\}", body).group(1)
            uses = [u for x in re.findall(r"\\uses\{([^}]*)\}", body + proof) for u in split_list(x)]
            lean = [u for x in re.findall(r"\\lean\{([^}]*)\}", body) for u in split_list(x)]
            nodes[lab] = dict(module=mod, uses=uses, lean=lean,
                              leanok="\\leanok" in body, file=f)
    return nodes, modules, declared


def closure(graph: dict[str, set[str]], start: str) -> set[str]:
    seen, stack = set(), list(graph.get(start, ()))
    while stack:
        x = stack.pop()
        if x not in seen:
            seen.add(x)
            stack.extend(graph.get(x, ()))
    return seen


def minimal_imports(nodes, modules):
    """Needed modules per module, and the minimal import lists (in chapter order)."""
    needed = {m: set() for m in modules}
    errors = []
    for lab, n in nodes.items():
        for u in n["uses"]:
            if u not in nodes:
                errors.append(f"{lab}: \\uses unknown label {u}")
                continue
            if nodes[u]["module"] != n["module"]:
                needed[n["module"]].add(nodes[u]["module"])
    # cycle check and chapter order
    pos = {m: i for i, m in enumerate(modules)}
    for m in modules:
        for d in needed[m]:
            if pos[d] > pos[m]:
                errors.append(f"module {m} uses the later module {d} (chapter order)")
    graph = {m: set(needed[m]) for m in modules}
    for m in modules:
        if m in closure(graph, m):
            errors.append(f"cycle through module {m}")
    minimal = {}
    for m in modules:
        reach = {d: closure(graph, d) for d in needed[m]}
        minimal[m] = sorted(d for d in needed[m]
                            if not any(d in reach[e] for e in needed[m] if e != d))
    return needed, minimal, errors


# ---------------------------------------------------------------- Lean side
DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|inductive|opaque)\s+([^\s:({\[]+)")


def lean_decls(path: Path) -> set[str]:
    names, ns = set(), []
    for line in path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if m := re.match(r"namespace\s+(\S+)", s):
            ns.append(m.group(1))
        elif m := re.match(r"end\s+(\S+)\s*$", s):
            if ns and ns[-1] == m.group(1):
                ns.pop()
        elif m := DECL_RE.match(s):
            name = m.group(2)
            if name.startswith("_root_."):
                names.add(name[len("_root_."):])
            else:
                names.add(".".join(ns + [name]))
    return names


def lean_imports(path: Path) -> list[str]:
    return [m.group(1) for m in re.finditer(r"^import\s+(\S+)", path.read_text(encoding="utf-8"), re.M)]


def module_path(mod: str) -> Path:
    return ROOT / (mod.replace(".", "/") + ".lean")


def check_lean(nodes, modules, needed, strict):
    files = sorted((ROOT / "FHW").rglob("*.lean"))
    where = defaultdict(list)
    for f in files:
        for n in lean_decls(f):
            where[n].append(f)
    problems, notyet, import_errors = [], 0, 0
    for lab, n in nodes.items():
        expected = module_path(n["module"])
        for name in n["lean"]:
            found = where.get(name, [])
            if not found:
                if n["leanok"]:
                    problems.append(f"missing  {name} ({lab}): marked \\leanok but not found")
                else:
                    notyet += 1
            elif expected not in found:
                rel = ", ".join(str(p.relative_to(ROOT)) for p in found)
                problems.append(f"move     {name} ({lab}): in {rel}, "
                                f"belongs in {expected.relative_to(ROOT)}")
    # imports
    lean_graph = {}
    for m in modules:
        p = module_path(m)
        if p.exists():
            lean_graph[m] = {i for i in lean_imports(p) if i.startswith("FHW.")}
    import_notes = []
    for m in modules:
        p = module_path(m)
        if not p.exists():
            import_notes.append(f"no file  {p.relative_to(ROOT)} (module {m})")
            continue
        reach = set(lean_graph[m])
        for d in list(lean_graph[m]):
            reach |= closure(lean_graph, d)
        for d in sorted(needed[m]):
            if d not in reach:
                import_notes.append(f"import   {m}: needs {d}")
                import_errors += 1
        allowed = set(needed[m])
        for d in needed[m]:
            allowed |= closure({k: set(v) for k, v in needed.items()}, d)
        for d in sorted(lean_graph[m]):
            if d not in allowed:
                import_notes.append(f"extra    {m}: imports {d}, which the blueprint does not need")
                import_errors += 1
        if "Mathlib" in lean_imports(p):
            import_notes.append(f"mathlib  {m}: imports all of Mathlib (narrow with #min_imports)")
    others = [f for f in files if f not in {module_path(m) for m in modules}]
    print("\nLean placement:")
    for line in problems or ["  ok: every formalized name is in the file of its module"]:
        print("  " + line)
    print(f"  ({notyet} names of nodes not yet formalized are not checked)")
    print("\nLean imports:")
    for line in import_notes or ["  ok"]:
        print("  " + line)
    if others:
        print("\nLean files that belong to no blueprint module:")
        for f in others:
            print("  " + str(f.relative_to(ROOT)))
    return strict and bool(problems or import_errors)


def main():
    args = sys.argv[1:]
    nodes, modules, declared = parse_blueprint()
    needed, minimal, errors = minimal_imports(nodes, modules)

    if "--write" in args:
        for f in chapter_files():
            text = f.read_text(encoding="utf-8")
            m = MOD_RE.search(text)
            if not m:
                continue
            imps = ", ".join(minimal[m.group(1)]) or NONE
            new = text[:m.start()] + "\\leanmodule{%s}{%s}" % (m.group(1), imps) + text[m.end():]
            if new != text:
                f.write_text(new, encoding="utf-8")
                print(f"updated imports of {m.group(1)}")
        nodes, modules, declared = parse_blueprint()

    for m in modules:
        if sorted(declared[m]) != minimal[m]:
            errors.append(f"module {m}: declared imports {declared[m] or [NONE]}, "
                          f"minimal imports {minimal[m] or [NONE]} (run with --write)")

    if "--markdown" in args:
        print("| Part | Chapter | Lean module | Imports (FHW) |")
        print("|---|---|---|---|")
        part, roman = "", 0
        content = (SRC / "content.tex").read_text(encoding="utf-8")
        for line in content.splitlines():
            if m := re.match(r"\\part\{(.*)\}", line.strip()):
                roman += 1
                part = ["I", "II", "III", "IV", "V", "VI", "VII", "VIII"][roman - 1]
            elif m := re.match(r"\\input\{([^}]*)\}", line.strip()):
                text = (SRC / (m.group(1) + ".tex")).read_text(encoding="utf-8")
                mm, t = MOD_RE.search(text), re.search(r"\\chapter\{(.*)\}", text)
                if not mm:
                    continue
                title = re.sub(r"\\texorpdfstring\{([^}]*)\}\{[^}]*\}", r"\1", t.group(1))
                for a, b in [("$\\omega$", "ω"), ("$\\R$", "ℝ"), ("$D_\\Sigma$", "D_Σ"), ("--", "–")]:
                    title = title.replace(a, b)
                imps = ", ".join(f"`{x}`" for x in minimal[mm.group(1)]) or "—"
                print(f"| {part} | {title} | `{mm.group(1)}` | {imps} |")
        return
    print(f"{len(nodes)} nodes in {len(modules)} modules")
    if "--graph" in args:
        for m in modules:
            print(f"  {m:32s} <- {', '.join(minimal[m]) or NONE}")
    for e in errors:
        print("error: " + e)
    if not errors:
        print("blueprint module structure: ok")
    fail = bool(errors)
    if "--lean" in args:
        fail |= check_lean(nodes, modules, needed, "--strict" in args)
    sys.exit(1 if fail else 0)


if __name__ == "__main__":
    main()
