import Mathlib

/-!
# Setting and statement (Chapter 2 of the blueprint)

Definability structures (`FHW.DefStructure`), ω-orders (`FHW.IsOmegaOrder`, with `FHW.Preceq`
for `⪯`) and the hypotheses of Proposition 3.8 (`FHW.Hyp`).

Following option (b) of the implementation note in Chapter 3, a definability structure assigns
definable sets `X ⊆ ℝ^α = (α → ℝ)` to every type `α` of variables, not only to `Fin n`; the
axioms are required for finite `α`. Variables can then be named by the constructors of a type.
The theorems `thm:main` and `cor:fo` stated in Chapter 2 are in `FHW/Main.lean`.
-/

namespace FHW

open Set

/-- A *definability structure* on `ℝ` (Definition `def:defstr`): for every finite type `α` of
variables, a family of *definable* subsets of `ℝ^α = (α → ℝ)`, closed under the operations under
which first-order definability is closed. -/
structure DefStructure where
  /-- `Def X`: the set `X ⊆ ℝ^α` is definable. The axioms constrain only finite `α`. -/
  Def : ∀ {α : Type}, Set (α → ℝ) → Prop
  /-- (S1) The empty set is definable. -/
  def_empty : ∀ {α : Type} [Finite α], Def (∅ : Set (α → ℝ))
  /-- (S1) Definable sets are closed under intersection. -/
  def_inter : ∀ {α : Type} [Finite α] {X Y : Set (α → ℝ)}, Def X → Def Y → Def (X ∩ Y)
  /-- (S1) Definable sets are closed under complement. -/
  def_compl : ∀ {α : Type} [Finite α] {X : Set (α → ℝ)}, Def X → Def Xᶜ
  /-- (S2) Reindexing along an arbitrary map `σ : α → β`. -/
  def_reindex : ∀ {α β : Type} [Finite α] [Finite β] (σ : α → β) {X : Set (α → ℝ)},
    Def X → Def {x : β → ℝ | x ∘ σ ∈ X}
  /-- (S3) Projection: existential quantification over the new variable `none : Option α`. -/
  def_exists : ∀ {α : Type} [Finite α] {X : Set (Option α → ℝ)},
    Def X → Def {x : α → ℝ | ∃ t : ℝ, Option.elim' t x ∈ X}
  /-- (S4) The order of `ℝ` is definable. -/
  def_lt : Def {x : Fin 2 → ℝ | x 0 < x 1}
  /-- (S5) Every real number is definable (parameters). -/
  def_const : ∀ a : ℝ, Def {x : Fin 1 → ℝ | x 0 = a}

/-- `Preceq D prec x y` is `x ⪯ y`: `x ≺ y`, or `x = y ∈ D` (Definition `def:omega`). -/
def Preceq (D : Set ℝ) (prec : ℝ → ℝ → Prop) (x y : ℝ) : Prop :=
  prec x y ∨ (x = y ∧ y ∈ D)

/-- `prec` is an *ω-order on `D`* (Definition `def:omega`). -/
structure IsOmegaOrder (D : Set ℝ) (prec : ℝ → ℝ → Prop) : Prop where
  /-- (O1) `x ≺ y` implies `x ∈ D` and `y ∈ D`. -/
  mem_of_prec : ∀ {x y : ℝ}, prec x y → x ∈ D ∧ y ∈ D
  /-- (O2) A map `ν : ℝ → ℕ`, bijective from `D` onto `ℕ`, with `x ≺ y ↔ ν x < ν y` on `D`. -/
  exists_rank : ∃ ν : ℝ → ℕ, BijOn ν D univ ∧ ∀ x ∈ D, ∀ y ∈ D, (prec x y ↔ ν x < ν y)

/-- A map `ν` as in (O2), fixed by choice. -/
noncomputable def IsOmegaOrder.rank {D : Set ℝ} {prec : ℝ → ℝ → Prop}
    (h : IsOmegaOrder D prec) : ℝ → ℕ :=
  h.exists_rank.choose

/-- The hypotheses `Hyp` of Proposition 3.8 (Definition `def:hyp`), for a definability
structure `S`, sets `U, D ⊆ ℝ`, a relation `prec` (written `≺`) and `g : ℝ⁴ → ℝ`, curried and
written `g c a b d`. -/
structure Hyp (S : DefStructure) (U D : Set ℝ) (prec : ℝ → ℝ → Prop)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- (H0) `U` is open. -/
  isOpen_U : IsOpen U
  /-- (H0) `U` is order-connected. -/
  ordConnected_U : U.OrdConnected
  /-- (H0) `U` is nonempty. -/
  nonempty_U : U.Nonempty
  /-- (H1) `≺` is an ω-order on `D`. -/
  omega : IsOmegaOrder D prec
  /-- (H2) `D` is dense in `U`. -/
  dense : ∀ a b : ℝ, a < b → Ioo a b ⊆ U → (Ioo a b ∩ D).Nonempty
  /-- (H3) `g` maps into `D` when `d ∈ D` (never used). -/
  g_mem : ∀ c a b d : ℝ, d ∈ D → g c a b d ∈ D
  /-- (H4) Every `e ⪯ d` is decoded on a subset of `(a, b)` with nonempty interior. -/
  interior_nonempty : ∀ a ∈ U, ∀ b ∈ U, a < b → ∀ d e : ℝ, Preceq D prec e d →
    (interior ({c | g c a b d = e} ∩ Ioo a b)).Nonempty
  /-- (H5) `D` is definable. -/
  def_D : S.Def {x : Fin 1 → ℝ | x 0 ∈ D}
  /-- (H5) `≺` is definable. -/
  def_prec : S.Def {x : Fin 2 → ℝ | prec (x 0) (x 1)}
  /-- (H5) The graph `Γ_g` of `g` on `ℝ³ × D` is definable. -/
  def_graph : S.Def {x : Fin 5 → ℝ | x 3 ∈ D ∧ x 4 = g (x 0) (x 1) (x 2) (x 3)}

end FHW
