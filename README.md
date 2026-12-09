# Defining every subset of a dense ω-order — Lean formalization

A Lean 4 + Mathlib formalization of

- **Proposition 3.8** of A. Fornasiero, P. Hieronymi, E. Walsberg,
  *How to avoid a compact set* (Adv. Math. 317, 2017). This is the ω-order
  version of Theorem A of Hieronymi–Tychonievich;
- its consequences for **expansions of the real field**: a dense ω-orderable
  set, or a discrete set `D ⊆ ℝⁿ` with `f : D → ℝ` of somewhere dense image,
  already gives `ℤ` and every open subset of every `ℝⁿ`;
- **in progress:** the **Strong Baire Category Theorem** (Theorem 4.1 of the
  same paper): in an expansion of `(ℝ,<,+)` without a dense ω-orderable set,
  every D_Σ set has interior or is nowhere dense. It rests on Lemmas 3.1–3.4
  of Hieronymi–Walsberg, which the blueprint also proves.
  Combined with the real-field results it gives a dichotomy: an expansion of
  the real field defines `ℤ`, or every D_Σ set has interior or is nowhere
  dense.

The mathematics is written out in full detail as a
[leanblueprint](https://github.com/PatrickMassot/leanblueprint) in
`blueprint/src/` (`content.tex` is the driver, one file per chapter in
`chapters/`).

**Status:** Proposition 3.8 and the real-field results (Parts II and III, and
the parts of Part I they use) are complete. Every node there is formalized and
proved, there is no `sorry`, and the main theorems use only the axioms
`propext`, `Classical.choice` and `Quot.sound`. The Strong Baire Category
Theorem (Part IV), the dichotomy (Part V) and the new nodes of Part I are
written in the blueprint and not yet formalized. The formalized declarations
are still in the flat files `FHW/*.lean` and are being moved to the module
layout below.

Links: [web site](https://phierony.github.io/omega-orders/) ·
[blueprint](https://phierony.github.io/omega-orders/blueprint/) ·
[blueprint (pdf)](https://phierony.github.io/omega-orders/blueprint.pdf) ·
[dependency graph](https://phierony.github.io/omega-orders/blueprint/dep_graph_document.html) ·
[API docs](https://phierony.github.io/omega-orders/docs/)

## Contents

```
FHW.lean, FHW/                Lean sources (namespace FHW)
lakefile.toml, lean-toolchain Lean project (Lean v4.36.0, Mathlib v4.36.0)
scripts/CheckDecls.lean       checks that every \lean{...} name in the blueprint exists
scripts/check_modules.py      checks the module structure (blueprint and Lean)
blueprint/src/                the blueprint (content.tex, chapters/*.tex)
home_page/                    project web site
.github/workflows/            CI: builds Lean, blueprint and docs; deploys the site
```

## Modules

The project is organized so that a development building on it imports only
what it needs. Each blueprint chapter is one Lean module (module
`FHW.A.B` is the file `FHW/A/B.lean`), and its imports are exactly the modules
of the nodes it uses. For example, `FHW.DSigma.Basic` needs only Part I, and
`FHW.SBCT.Main` does not import Proposition 3.8. Only
`FHW.Definability.Bridge` and the `FirstOrder` modules import Mathlib's model
theory. Each Lean file should import only the Mathlib files it needs, not
all of Mathlib (the existing flat files still do; this is fixed in the move).

| Part | Chapter | Lean module | Imports (FHW) |
|---|---|---|---|
| I | Definability structures | `FHW.Definability.Structure` | — |
| I | First-order definability | `FHW.Definability.Bridge` | `FHW.Definability.Structure` |
| I | Facts about ω-orders | `FHW.Order.OmegaOrder` | — |
| I | Definability toolkit | `FHW.Definability.Toolkit` | `FHW.Definability.Structure`, `FHW.Order.OmegaOrder` |
| I | Elementary facts about ℝ | `FHW.Analysis.RealFacts` | — |
| I | Separated sets, gaps and endpoints | `FHW.Analysis.Gaps` | — |
| I | Discrete sets and their ranks | `FHW.Analysis.DiscreteSets` | `FHW.Order.OmegaOrder` |
| I | Dense ω-orderable sets | `FHW.Definability.DenseOmega` | `FHW.Analysis.RealFacts`, `FHW.Definability.Toolkit` |
| I | Expansions of the ordered additive group | `FHW.Definability.Additive` | `FHW.Definability.Toolkit` |
| I | Expansions of the real field | `FHW.Definability.Field` | `FHW.Definability.Additive` |
| I | Definable families | `FHW.Definability.Families` | `FHW.Definability.Additive` |
| I | D_Σ sets | `FHW.DSigma.Basic` | `FHW.Definability.Families` |
| I | Baire category and a Kuratowski–Ulam lemma | `FHW.Topology.KuratowskiUlam` | — |
| II | Proposition 3.8: hypotheses | `FHW.Prop38.Hyp` | `FHW.Definability.Structure`, `FHW.Order.OmegaOrder` |
| II | Consequences of density | `FHW.Prop38.Density` | `FHW.Analysis.RealFacts`, `FHW.Prop38.Hyp` |
| II | Neighbours, left approximations and decoding | `FHW.Prop38.Decoding` | `FHW.Order.OmegaOrder` |
| II | Definability of the decoding | `FHW.Prop38.DecodingDef` | `FHW.Definability.Toolkit`, `FHW.Prop38.Decoding`, `FHW.Prop38.Hyp` |
| II | The construction | `FHW.Prop38.Construction` | `FHW.Prop38.Decoding`, `FHW.Prop38.Density` |
| II | Proof of Proposition 3.8 | `FHW.Prop38.Main` | `FHW.Prop38.Construction`, `FHW.Prop38.DecodingDef` |
| II | Proposition 3.8: first-order form | `FHW.Prop38.FirstOrder` | `FHW.Definability.Bridge`, `FHW.Prop38.Main` |
| III | Squeezing ℝ into an interval | `FHW.RealField.Squeeze` | — |
| III | Decoding with the field operations | `FHW.RealField.Decoding` | `FHW.Definability.DenseOmega`, `FHW.Definability.Field`, `FHW.Prop38.Hyp`, `FHW.RealField.Squeeze` |
| III | The integers and the open sets | `FHW.RealField.Integers` | `FHW.Prop38.Main`, `FHW.RealField.Decoding` |
| III | Discrete sets with a somewhere dense image | `FHW.RealField.Discrete` | `FHW.Analysis.DiscreteSets`, `FHW.RealField.Integers` |
| III | Expansions of the real field: first-order forms | `FHW.RealField.FirstOrder` | `FHW.Definability.Bridge`, `FHW.RealField.Discrete` |
| IV | Monotone families of nowhere dense sets | `FHW.SBCT.OneDim` | `FHW.Analysis.Gaps`, `FHW.Definability.DenseOmega`, `FHW.Definability.Families` |
| IV | Proof of the Strong Baire Category Theorem | `FHW.SBCT.Main` | `FHW.DSigma.Basic`, `FHW.SBCT.OneDim`, `FHW.Topology.KuratowskiUlam` |
| IV | The Strong Baire Category Theorem: first-order form | `FHW.SBCT.FirstOrder` | `FHW.Definability.Bridge`, `FHW.SBCT.Main` |
| V | A dichotomy for expansions of the real field | `FHW.Dichotomy` | `FHW.RealField.Integers`, `FHW.SBCT.Main` |

`python scripts/check_modules.py` checks that the declared imports of the
blueprint chapters are the minimal ones; `--write` fills them in, `--graph`
prints the module graph, `--markdown` prints this table, and `--lean` checks
that every formalized declaration is in the file of its module and that the
Lean imports agree (`--strict` turns problems into errors). CI runs it with
`--lean`.

## Building

The Lean code needs [elan](https://github.com/leanprover/elan). In the project
folder:

```
lake exe cache get     # download the prebuilt Mathlib
lake build
```

The blueprint needs [leanblueprint](https://github.com/PatrickMassot/leanblueprint)
(with Graphviz and `pygraphviz`) and a LaTeX distribution with XeLaTeX:

```
leanblueprint pdf          # blueprint/print/print.pdf
leanblueprint web          # blueprint/web/
leanblueprint checkdecls   # every \lean{...} name exists in Lean
leanblueprint serve        # http://localhost:8000
python scripts/check_modules.py --lean   # module structure
```
