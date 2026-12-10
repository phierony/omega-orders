import FHW.Definability.Additive
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Expansions of the real field

Blueprint chapter `chap:field-def` (`blueprint/src/chapters/field-definability.tex`).
-/

namespace FHW

open Set

/-! ### Setting -/

/-- `S` expands the real field: the graphs of `+` and `·` are definable
(Definition `def:field`). -/
structure DefStructure.ExpandsField (S : DefStructure) : Prop where
  /-- The graph of addition is definable. -/
  def_add : S.Def {x : Fin 3 → ℝ | x 2 = x 0 + x 1}
  /-- The graph of multiplication is definable. -/
  def_mul : S.Def {x : Fin 3 → ℝ | x 2 = x 0 * x 1}

/-- Lemma `lem:field-add`: an expansion of the real field expands `(ℝ, <, +)`. -/
theorem DefStructure.ExpandsField.expandsAdd {S : DefStructure} (hS : S.ExpandsField) :
    S.ExpandsAdd :=
  ⟨hS.def_add⟩

/-! ### Polynomial predicates -/

/-- Lemma `lem:poly-graph`: the graph `y = p(x)` of a polynomial, with `y` the variable `none`. -/
protected theorem DefStructure.DefPred.eq_eval {S : DefStructure} (hS : S.ExpandsField)
    {ι : Type} [Finite ι] (p : MvPolynomial ι ℝ) :
    S.DefPred fun x : Option ι → ℝ ↦ x none = MvPolynomial.eval (x ∘ some) p := by
  refine MvPolynomial.induction_on
    (motive := fun p ↦ S.DefPred fun x : Option ι → ℝ ↦ x none = MvPolynomial.eval (x ∘ some) p)
    p ?_ ?_ ?_
  · -- constants
    intro a
    exact (DefPred.eq_const none a).of_iff fun x ↦ by simp
  · -- sums: `y = q(x) + r(x)` iff `∃ s t, s = q(x) ∧ t = r(x) ∧ y = s + t`;
    -- in `Option (Option (Option ι))`, `none` is `t` and `some none` is `s`
    intro q r hq hr
    have hA := hq.reindex (Option.elim' (some none) (fun i ↦ some (some (some i))) :
      Option ι → Option (Option (Option ι)))
    have hB := hr.reindex
      (Option.elim' none (fun i ↦ some (some (some i))) : Option ι → Option (Option (Option ι)))
    have hC : S.DefPred fun w : Option (Option (Option ι)) → ℝ ↦
        w (some (some none)) = w (some none) + w none :=
      ((show S.DefPred fun x : Fin 3 → ℝ ↦ x 2 = x 0 + x 1 from hS.def_add).reindex
        ![some none, none, some (some none)]).of_iff fun _ ↦ Iff.rfl
    refine (DefPred.exists_option (DefPred.exists_option ((hA.and hB).and hC))).of_iff
      fun x ↦ ?_
    change (∃ s t, (s = MvPolynomial.eval (x ∘ some) q ∧ t = MvPolynomial.eval (x ∘ some) r) ∧
      x none = s + t) ↔ _
    rw [map_add]
    constructor
    · rintro ⟨s, t, ⟨rfl, rfl⟩, h⟩
      exact h
    · intro h
      exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  · -- products with a variable: `y = q(x) * x_i` iff `∃ s, s = q(x) ∧ y = s * x_i`
    intro q i hq
    have hA := hq.reindex
      (Option.elim' none (fun j ↦ some (some j)) : Option ι → Option (Option ι))
    have hC : S.DefPred fun w : Option (Option ι) → ℝ ↦
        w (some none) = w none * w (some (some i)) :=
      ((show S.DefPred fun x : Fin 3 → ℝ ↦ x 2 = x 0 * x 1 from hS.def_mul).reindex
        ![none, some (some i), some none]).of_iff fun _ ↦ Iff.rfl
    refine (DefPred.exists_option (hA.and hC)).of_iff fun x ↦ ?_
    change (∃ s, s = MvPolynomial.eval (x ∘ some) q ∧ x none = s * x (some i)) ↔ _
    rw [map_mul, MvPolynomial.eval_X]
    constructor
    · rintro ⟨s, rfl, h⟩
      exact h
    · intro h
      exact ⟨_, rfl, h⟩

/-- A definable binary relation between the values of two polynomials is definable. -/
private theorem DefStructure.DefPred.poly_rel {S : DefStructure} (hS : S.ExpandsField)
    {α : Type} [Finite α] {R : ℝ → ℝ → Prop} (hR : S.DefPred fun x : Fin 2 → ℝ ↦ R (x 0) (x 1))
    (p q : MvPolynomial α ℝ) :
    S.DefPred fun x : α → ℝ ↦ R (MvPolynomial.eval x p) (MvPolynomial.eval x q) := by
  -- in `Option (Option α)`, `none` is `t = q(x)` and `some none` is `s = p(x)`
  have hP := (DefStructure.DefPred.eq_eval hS p).reindex
    (Option.elim' (some none) (fun a ↦ some (some a)) : Option α → Option (Option α))
  have hQ := (DefStructure.DefPred.eq_eval hS q).reindex
    (Option.elim' none (fun a ↦ some (some a)) : Option α → Option (Option α))
  have hR' := hR.reindex ![(some none : Option (Option α)), none]
  refine (DefPred.exists_option (DefPred.exists_option ((hP.and hQ).and hR'))).of_iff
    fun x ↦ ?_
  change (∃ s t, (s = MvPolynomial.eval x p ∧ t = MvPolynomial.eval x q) ∧ R s t) ↔ _
  constructor
  · rintro ⟨s, t, ⟨rfl, rfl⟩, h⟩
    exact h
  · intro h
    exact ⟨_, _, ⟨rfl, rfl⟩, h⟩

/-- Lemma `lem:poly`: polynomial equations. -/
protected theorem DefStructure.DefPred.poly_eq {S : DefStructure} (hS : S.ExpandsField)
    {α : Type} [Finite α] (p q : MvPolynomial α ℝ) :
    S.DefPred fun x : α → ℝ ↦ MvPolynomial.eval x p = MvPolynomial.eval x q :=
  DefStructure.DefPred.poly_rel hS (R := fun s t ↦ s = t) (DefPred.eq 0 1) p q

/-- Lemma `lem:poly`: strict polynomial inequalities. -/
protected theorem DefStructure.DefPred.poly_lt {S : DefStructure} (hS : S.ExpandsField)
    {α : Type} [Finite α] (p q : MvPolynomial α ℝ) :
    S.DefPred fun x : α → ℝ ↦ MvPolynomial.eval x p < MvPolynomial.eval x q :=
  DefStructure.DefPred.poly_rel hS (R := fun s t ↦ s < t) (DefPred.lt 0 1) p q

/-- Lemma `lem:poly`: weak polynomial inequalities. -/
protected theorem DefStructure.DefPred.poly_le {S : DefStructure} (hS : S.ExpandsField)
    {α : Type} [Finite α] (p q : MvPolynomial α ℝ) :
    S.DefPred fun x : α → ℝ ↦ MvPolynomial.eval x p ≤ MvPolynomial.eval x q :=
  DefStructure.DefPred.poly_rel hS (R := fun s t ↦ s ≤ t) (DefPred.le 0 1) p q

end FHW
