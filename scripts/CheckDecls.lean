import Lean

/-!
# `lake exe checkdecls <file>`

Checks that every declaration name in `<file>` (one name per line, as written
to `blueprint/lean_decls` by `leanblueprint web`) exists in the environment of
the library `FHW`. It is run by `leanblueprint checkdecls` and by the
blueprint step of CI (`docgen-action`), both as
`lake exe checkdecls blueprint/lean_decls`.

This replaces the `checkdecls` package (PatrickMassot/checkdecls). Its
executable links Lake, and Mathlib imports Lake modules as well, so importing
`FHW` there fails with
`invalid environment extension, 'Lake.packageAttr' has already been used`.
This version links only `Lean`, so the initializers of the imported Lake
modules run exactly once.
-/

open Lean

/-- The modules whose environment is checked. -/
def rootModules : Array Import := #[{ module := `FHW }]

unsafe def main (args : List String) : IO UInt32 := do
  let [file] := args
    | IO.eprintln "Usage: lake exe checkdecls <file with one declaration name per line>"
      return 1
  let filename : System.FilePath := file
  unless ← filename.pathExists do
    IO.eprintln s!"Could not find declaration list {filename}."
    return 1
  -- `lake exe` sets `LEAN_PATH` and `LEAN_SYSROOT`, so the build of `FHW` and
  -- of its dependencies is found.
  initSearchPath (← findSysroot)
  -- Run the initializers of the imported modules (environment extensions and
  -- attributes), as needed to import Mathlib.
  enableInitializersExecution
  let env ← importModules rootModules {}
  let mut ok := true
  for line in ← IO.FS.lines filename do
    let name : String := line.trimAscii.toString
    if name.isEmpty then continue
    unless env.contains name.toName do
      IO.println s!"{name} is missing."
      ok := false
  return if ok then 0 else 1
