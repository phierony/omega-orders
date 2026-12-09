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

The mathematics is written out in full detail as a
[leanblueprint](https://github.com/PatrickMassot/leanblueprint) in
`blueprint/src/content.tex`.

**Status:** Chapters 1–11 (Proposition 3.8 and the real-field results) are
complete. Every node there is formalized and proved in `FHW/`, there is no
`sorry`, and the main theorems use only the axioms `propext`,
`Classical.choice` and `Quot.sound`. Chapters 12–15 (the Strong Baire Category
Theorem) are written in the blueprint and not yet formalized.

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
blueprint/src/                the blueprint (content.tex is the main file)
home_page/                    project web site
.github/workflows/            CI: builds Lean, blueprint and docs; deploys the site
```

| Blueprint chapter                                     | Lean file               |
|-------------------------------------------------------|-------------------------|
| 2 Setting and statement                               | `FHW/Setting.lean`      |
| 2 Bridge to Mathlib model theory                      | `FHW/Bridge.lean`       |
| 3 Definability toolkit                                | `FHW/Toolkit.lean`      |
| 4 Facts about ω-orders                                | `FHW/OmegaOrder.lean`   |
| 5 Elementary facts about ℝ                            | `FHW/RealFacts.lean`    |
| 6 Consequences of density                             | `FHW/Density.lean`      |
| 7 Neighbours, left approximations and decoding        | `FHW/Decoding.lean`     |
| 8 Definability of the decoding                        | `FHW/DecodingDef.lean`  |
| 9 The construction                                    | `FHW/Construction.lean` |
| 10 Proof of Proposition 3.8 and the main theorem      | `FHW/Main.lean`         |
| 11.1–11.5 Real field: polynomials, squeeze map, ℤ     | `FHW/Field.lean`        |
| 11.6 Discrete sets with somewhere dense image         | `FHW/Discrete.lean`     |
| 12 SBCT: setting, families, D_Σ sets (planned)        | `FHW/SBCT/Setting.lean` |
| 13 Monotone families of nowhere dense sets (planned)  | `FHW/SBCT/OneDim.lean`  |
| 14 D_Σ sets and Baire category (planned)              | `FHW/SBCT/DSigma.lean`  |
| 15 Proof of the SBCT (planned)                        | `FHW/SBCT/Main.lean`    |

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
```
