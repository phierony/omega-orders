import FHW.Definability.Toolkit
import FHW.Prop38.Decoding
import FHW.Prop38.Hyp
import Mathlib

/-!
# Definability of the decoding

Blueprint chapter `chap:defdecode` (`blueprint/src/chapters/prop38-decoding-def.tex`).
-/

namespace FHW

open Set

variable {S : DefStructure} {U D : Set ℝ} {prec : ℝ → ℝ → Prop} {g : ℝ → ℝ → ℝ → ℝ → ℝ}

namespace Hyp

open DefStructure

/-- Lemma `lem:def-nbr` for left neighbours. -/
theorem defPred_isLeftNbr (h : Hyp S U D prec g) {α : Type} [Finite α] (i j k : α) :
    S.DefPred fun x : α → ℝ ↦ IsLeftNbr D prec (x i) (x j) (x k) := by
  -- the variable `t` of `∀ t` is the coordinate `none` of `Option α`
  have hall : S.DefPred fun x : α → ℝ ↦ ∀ t, Preceq D prec t (x j) → t < x i → t ≤ x k :=
    (DefPred.forall_option ((DefPred.preceq h.def_D h.def_prec none (some j)).imp
      ((DefPred.lt none (some i)).imp (DefPred.le none (some k))))).of_iff fun _ ↦ Iff.rfl
  exact ((DefPred.mem h.def_D j).and ((DefPred.preceq h.def_D h.def_prec k j).and
    ((DefPred.lt k i).and hall))).of_iff fun _ ↦ Iff.rfl

/-- Lemma `lem:def-nbr` for right neighbours. -/
theorem defPred_isRightNbr (h : Hyp S U D prec g) {α : Type} [Finite α] (i j k : α) :
    S.DefPred fun x : α → ℝ ↦ IsRightNbr D prec (x i) (x j) (x k) := by
  have hall : S.DefPred fun x : α → ℝ ↦ ∀ t, Preceq D prec t (x j) → x i < t → x k ≤ t :=
    (DefPred.forall_option ((DefPred.preceq h.def_D h.def_prec none (some j)).imp
      ((DefPred.lt (some i) none).imp (DefPred.le (some k) none)))).of_iff fun _ ↦ Iff.rfl
  exact ((DefPred.mem h.def_D j).and ((DefPred.preceq h.def_D h.def_prec k j).and
    ((DefPred.lt i k).and hall))).of_iff fun _ ↦ Iff.rfl

/-- Lemma `lem:def-leftapprox`. -/
theorem defPred_mem_leftApprox (h : Hyp S U D prec g) {α : Type} [Finite α] (i j : α) :
    S.DefPred fun x : α → ℝ ↦ x j ∈ leftApprox D prec (x i) :=
  (h.defPred_isLeftNbr i j j).of_iff fun _ ↦ Iff.rfl

/-- Lemma `lem:def-decodes`. -/
theorem defPred_decodes (h : Hyp S U D prec g) {α : Type} [Finite α] (i j k : α) :
    S.DefPred fun x : α → ℝ ↦ Decodes D prec g (x i) (x j) (x k) := by
  -- coordinates of `Option (Option α)`: `none` is `b`, `some none` is `a`
  have hQ : S.DefPred fun w : Option (Option α) → ℝ ↦
      IsLeftNbr D prec (w (some (some i))) (w (some (some j))) (w (some none)) ∧
      IsRightNbr D prec (w (some (some i))) (w (some (some j))) (w none) ∧
      (w (some (some j)) ∈ D ∧
        w (some (some k)) = g (w (some (some i))) (w (some none)) (w none) (w (some (some j)))) :=
    (h.defPred_isLeftNbr (some (some i)) (some (some j)) (some none)).and
      ((h.defPred_isRightNbr (some (some i)) (some (some j)) none).and
        (DefPred.graph h.def_graph (some (some i)) (some none) none (some (some k))
          (some (some j))))
  refine (DefPred.exists_option (DefPred.exists_option hQ)).of_iff fun x ↦ ?_
  constructor
  · rintro ⟨a, b, hL, hR, -, hz⟩
    exact ⟨a, b, hL, hR, hz⟩
  · rintro ⟨a, b, hL, hR, hz⟩
    exact ⟨a, b, hL, hR, hL.1, hz⟩

/-- Lemma `lem:def-coded`. -/
theorem def_codedSet (h : Hyp S U D prec g) {ι : Type} [Finite ι] (δ γ : ℝ) (c : ι → ℝ) :
    S.Def (codedSet D prec g δ γ c) := by
  -- coordinates: `inl none` is `e`, `inl (some i)` is `x i`; `inr none` is `δ`,
  -- `inr (some none)` is `γ` and `inr (some (some i))` is `c i`
  have hQ : S.DefPred fun w : Option ι ⊕ Option (Option ι) → ℝ ↦
      w (Sum.inl none) ∈ leftApprox D prec (w (Sum.inr (some none))) ∧
      Preceq D prec (w (Sum.inr none)) (w (Sum.inl none)) ∧
      ∀ i, Decodes D prec g (w (Sum.inr (some (some i)))) (w (Sum.inl none))
        (w (Sum.inl (some i))) :=
    (h.defPred_mem_leftApprox (α := Option ι ⊕ Option (Option ι)) (Sum.inr (some none))
      (Sum.inl none)).and
      ((DefPred.preceq (α := Option ι ⊕ Option (Option ι)) h.def_D h.def_prec (Sum.inr none)
        (Sum.inl none)).and
        (DefPred.forall_finite fun i ↦ h.defPred_decodes (α := Option ι ⊕ Option (Option ι))
          (Sum.inr (some (some i))) (Sum.inl none) (Sum.inl (some i))))
  have hY := DefPred.exists_option (DefPred.subst_sum hQ (Option.elim' δ (Option.elim' γ c)))
  change S.DefPred fun x ↦
    ∃ e, e ∈ leftApprox D prec γ ∧ Preceq D prec δ e ∧ ∀ i, Decodes D prec g (c i) e (x i)
  exact hY.of_iff fun _ ↦ Iff.rfl

end Hyp

end FHW
