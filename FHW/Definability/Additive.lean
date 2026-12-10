import FHW.Definability.Toolkit

/-!
# Expansions of the ordered additive group

Blueprint chapter `chap:additive` (`blueprint/src/chapters/additive.tex`).
-/

namespace FHW

open Set

/-- `S` expands `(ℝ, <, +)`: the graph of addition is definable (Definition `def:add`). -/
structure DefStructure.ExpandsAdd (S : DefStructure) : Prop where
  /-- The graph of addition is definable. -/
  def_add : S.Def {x : Fin 3 → ℝ | x 2 = x 0 + x 1}

namespace DefStructure.DefPred

variable {S : DefStructure} {α : Type} [Fintype α]

/-- Lemma `lem:lin`: the graph `y = ∑ i, n i * x i + c` of an integer linear function, as a
predicate of `snoc(x, y)`, is definable. -/
theorem eq_linear (hS : S.ExpandsAdd) (n : α → ℤ) (c : ℝ) :
    S.DefPred fun y : Option α → ℝ ↦ y none = ∑ i, (n i : ℝ) * y (some i) + c := by
  sorry

/-- Lemma `lem:lin`: `∑ i, n i * x i + c = 0` is definable. -/
theorem linear_eq (hS : S.ExpandsAdd) (n : α → ℤ) (c : ℝ) :
    S.DefPred fun x : α → ℝ ↦ ∑ i, (n i : ℝ) * x i + c = 0 := by
  sorry

/-- Lemma `lem:lin`: `∑ i, n i * x i + c < 0` is definable. -/
theorem linear_lt (hS : S.ExpandsAdd) (n : α → ℤ) (c : ℝ) :
    S.DefPred fun x : α → ℝ ↦ ∑ i, (n i : ℝ) * x i + c < 0 := by
  sorry

/-- Lemma `lem:lin`: `∑ i, n i * x i + c ≤ 0` is definable. -/
theorem linear_le (hS : S.ExpandsAdd) (n : α → ℤ) (c : ℝ) :
    S.DefPred fun x : α → ℝ ↦ ∑ i, (n i : ℝ) * x i + c ≤ 0 := by
  sorry

end DefStructure.DefPred

end FHW
