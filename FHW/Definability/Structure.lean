import Mathlib.Basic.Finite.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Continuity

/-!
# Definability structures

Blueprint chapter `chap:defstr` (`blueprint/src/chapters/definability-structure.tex`).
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

end FHW
