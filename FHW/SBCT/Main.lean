import FHW.DSigma.Basic
import FHW.SBCT.OneDim
import FHW.Topology.KuratowskiUlam

/-!
# Proof of the Strong Baire Category Theorem

Blueprint chapter `chap:sbct-proof` (`blueprint/src/chapters/sbct-main.tex`), following the proof
of Theorem 4.1 of Fornasiero–Hieronymi–Walsberg.

For a finite type `α`, the statement `P(α)` of the blueprint is written out:
`∀ A : Set (α → ℝ), S.IsDSigma A → (interior A).Nonempty ∨ IsNowhereDense A`.
-/

namespace FHW

open Set

namespace DefStructure

variable {S : DefStructure}

/-- Theorem `thm:sbct-one` (1) (FHW, Corollary 3.6): a `D_Σ` subset of `ℝ` with empty interior is
nowhere dense. -/
theorem isNowhereDense_of_isDSigmaReal (hS : S.ExpandsAdd) (hND : S.NoDenseOmega) {E : Set ℝ}
    (hE : S.IsDSigmaReal E) (hint : interior E = ∅) : IsNowhereDense E := by
  sorry

/-- Theorem `thm:sbct-one` (2): a `D_Σ` subset of `ℝ` that is dense in an interval `(a, b)`,
`a < b`, has nonempty interior. -/
theorem interior_nonempty_of_isDSigmaReal (hS : S.ExpandsAdd) (hND : S.NoDenseOmega)
    {E : Set ℝ} (hE : S.IsDSigmaReal E) {a b : ℝ} (hab : a < b) (h : Ioo a b ⊆ closure E) :
    (interior E).Nonempty := by
  sorry

/-- Lemma `lem:sbct-empty`: with no coordinates, every set has nonempty interior or is nowhere
dense. -/
theorem sbct_of_isEmpty {α : Type*} [IsEmpty α] (A : Set (α → ℝ)) :
    (interior A).Nonempty ∨ IsNowhereDense A := by
  sorry

/-- Lemma `lem:sbct-dense-of`: if `P(α)` holds, `A ⊆ ℝ^α` is `D_Σ` and dense in the open set
`W`, then the interior of `A` is dense in `W`. -/
theorem subset_closure_interior_of_sbct (hS : S.ExpandsAdd) {α : Type} [Finite α]
    (hP : ∀ A : Set (α → ℝ), S.IsDSigma A → (interior A).Nonempty ∨ IsNowhereDense A)
    {A W : Set (α → ℝ)} (hA : S.IsDSigma A) (hW : IsOpen W) (hWA : W ⊆ closure A) :
    W ⊆ closure (interior A) := by
  sorry

/-- Lemma `lem:sbct-step`: `P(α)` implies `P(Option α)`. -/
theorem sbct_option (hS : S.ExpandsAdd) (hND : S.NoDenseOmega) {α : Type} [Finite α]
    (h : ∀ A : Set (α → ℝ), S.IsDSigma A → (interior A).Nonempty ∨ IsNowhereDense A) :
    ∀ A : Set (Option α → ℝ), S.IsDSigma A → (interior A).Nonempty ∨ IsNowhereDense A := by
  sorry

/-- Theorem `thm:sbct` (Strong Baire Category Theorem; FHW, Theorem 4.1): if `S` expands
`(ℝ, <, +)` and `NoDense(S)` holds, then every `D_Σ` set has nonempty interior or is nowhere
dense. -/
theorem sbct (hS : S.ExpandsAdd) (hND : S.NoDenseOmega) {α : Type} [Finite α]
    {A : Set (α → ℝ)} (hA : S.IsDSigma A) : (interior A).Nonempty ∨ IsNowhereDense A := by
  sorry

/-- Theorem `thm:sbct-dense`: under the hypotheses of `sbct`, if `A` is dense in the open set
`W`, then the interior of `A` is dense in `W`. -/
theorem sbct_dense (hS : S.ExpandsAdd) (hND : S.NoDenseOmega) {α : Type} [Finite α]
    {A W : Set (α → ℝ)} (hA : S.IsDSigma A) (hW : IsOpen W) (hWA : W ⊆ closure A) :
    W ⊆ closure (interior A) := by
  sorry

end DefStructure

end FHW
