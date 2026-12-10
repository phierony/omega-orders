import FHW.Definability.Toolkit
import Mathlib.Tactic.Ring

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

variable {S : DefStructure}

/-! ### Good functions (proof of Lemma `lem:lin`) -/

/-- `f : ℝ^α → ℝ` is *good* if the predicate `y = f x` of `snoc(x, y)` is definable. -/
private def Good (S : DefStructure) {α : Type} (f : (α → ℝ) → ℝ) : Prop :=
  S.DefPred fun y : Option α → ℝ ↦ y none = f (y ∘ some)

section Good

variable {α : Type} [Finite α]

omit [Finite α] in
private theorem Good.congr {f g : (α → ℝ) → ℝ} (hf : Good S f) (h : ∀ x, f x = g x) :
    Good S g :=
  DefPred.of_iff hf fun y ↦ by rw [h]

private theorem good_const (c : ℝ) : Good S fun _ : α → ℝ ↦ c :=
  DefPred.eq_const none c

private theorem good_coord (i : α) : Good S fun x : α → ℝ ↦ x i :=
  DefPred.eq none (some i)

/-- Sums of good functions are good: `y = f x + g x` iff
`∃ p q, (p = f x ∧ q = g x) ∧ y = p + q`. -/
private theorem Good.add (hS : S.ExpandsAdd) {f g : (α → ℝ) → ℝ} (hf : Good S f)
    (hg : Good S g) : Good S fun x ↦ f x + g x := by
  -- in `Option (Option (Option α))`, `none` is `q` and `some none` is `p`
  have hA := DefPred.reindex
    (Option.elim' (some none) (fun i ↦ some (some (some i))) :
      Option α → Option (Option (Option α))) hf
  have hB := DefPred.reindex
    (Option.elim' none (fun i ↦ some (some (some i))) :
      Option α → Option (Option (Option α))) hg
  have hC : S.DefPred fun w : Option (Option (Option α)) → ℝ ↦
      w (some (some none)) = w (some none) + w none :=
    ((show S.DefPred fun x : Fin 3 → ℝ ↦ x 2 = x 0 + x 1 from hS.def_add).reindex
      ![some none, none, some (some none)]).of_iff fun _ ↦ Iff.rfl
  refine (DefPred.exists_option (DefPred.exists_option ((hA.and hB).and hC))).of_iff
    fun y ↦ ?_
  change (∃ p q, (p = f (y ∘ some) ∧ q = g (y ∘ some)) ∧ y none = p + q) ↔ _
  constructor
  · rintro ⟨p, q, ⟨rfl, rfl⟩, h⟩
    exact h
  · intro h
    exact ⟨_, _, ⟨rfl, rfl⟩, h⟩

/-- Negatives of good functions are good: `y = -f x` iff `∃ p z, (p = f x ∧ z = 0) ∧ z = p + y`. -/
private theorem Good.neg (hS : S.ExpandsAdd) {f : (α → ℝ) → ℝ} (hf : Good S f) :
    Good S fun x ↦ -f x := by
  -- in `Option (Option (Option α))`, `none` is `z` and `some none` is `p`
  have hA := DefPred.reindex
    (Option.elim' (some none) (fun i ↦ some (some (some i))) :
      Option α → Option (Option (Option α))) hf
  have hZ : S.DefPred fun w : Option (Option (Option α)) → ℝ ↦ w none = 0 :=
    DefPred.eq_const none 0
  have hC : S.DefPred fun w : Option (Option (Option α)) → ℝ ↦
      w none = w (some none) + w (some (some none)) :=
    ((show S.DefPred fun x : Fin 3 → ℝ ↦ x 2 = x 0 + x 1 from hS.def_add).reindex
      ![some none, some (some none), none]).of_iff fun _ ↦ Iff.rfl
  refine (DefPred.exists_option (DefPred.exists_option ((hA.and hZ).and hC))).of_iff
    fun y ↦ ?_
  change (∃ p z, (p = f (y ∘ some) ∧ z = 0) ∧ z = p + y none) ↔ y none = -f (y ∘ some)
  constructor
  · rintro ⟨p, z, ⟨rfl, rfl⟩, h⟩
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h.symm
  · intro h
    exact ⟨_, _, ⟨rfl, rfl⟩, by rw [h]; ring⟩

/-- `x ↦ n * x i` is good, by induction on `n : ℤ`. -/
private theorem good_int_mul (hS : S.ExpandsAdd) (n : ℤ) (i : α) :
    Good S fun x : α → ℝ ↦ (n : ℝ) * x i := by
  refine Int.induction_on n ?_ ?_ ?_
  · exact Good.congr (good_const 0) fun x ↦ by simp
  · intro k hk
    exact Good.congr (Good.add hS hk (good_coord i)) fun x ↦ by push_cast; ring
  · intro k hk
    exact Good.congr (Good.add hS hk (Good.neg hS (good_coord i))) fun x ↦ by push_cast; ring

/-- `x ↦ ∑ i ∈ s, n i * x i` is good, by induction on the finite set `s`. -/
private theorem good_sum (hS : S.ExpandsAdd) (n : α → ℤ) (s : Finset α) :
    Good S fun x : α → ℝ ↦ ∑ i ∈ s, (n i : ℝ) * x i := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact Good.congr (good_const 0) fun x ↦ by simp
  · intro i s hi ih
    exact Good.congr (Good.add hS (good_int_mul hS (n i) i) ih) fun x ↦
      (Finset.sum_insert hi).symm

end Good

/-! ### Lemma `lem:lin` -/

variable {α : Type} [Fintype α]

/-- Lemma `lem:lin`: the graph `y = ∑ i, n i * x i + c` of an integer linear function, as a
predicate of `snoc(x, y)`, is definable. -/
theorem eq_linear (hS : S.ExpandsAdd) (n : α → ℤ) (c : ℝ) :
    S.DefPred fun y : Option α → ℝ ↦ y none = ∑ i, (n i : ℝ) * y (some i) + c := by
  have h := Good.add hS (good_sum hS n Finset.univ) (good_const c)
  exact DefPred.of_iff h fun _ ↦ Iff.rfl

/-- A definable relation `R` between `∑ i, n i * x i + c` and `0` is definable:
`∃ t z, (t = ∑ i, n i * x i + c ∧ z = 0) ∧ R t z`. -/
private theorem linear_rel (hS : S.ExpandsAdd) {R : ℝ → ℝ → Prop}
    (hR : S.DefPred fun x : Fin 2 → ℝ ↦ R (x 0) (x 1)) (n : α → ℤ) (c : ℝ) :
    S.DefPred fun x : α → ℝ ↦ R (∑ i, (n i : ℝ) * x i + c) 0 := by
  -- in `Option (Option α)`, `none` is `z` and `some none` is `t`
  have hL := DefPred.reindex
    (Option.elim' (some none) (fun i ↦ some (some i)) : Option α → Option (Option α))
    (eq_linear hS n c)
  have hZ : S.DefPred fun w : Option (Option α) → ℝ ↦ w none = 0 := DefPred.eq_const none 0
  have hR' := hR.reindex ![(some none : Option (Option α)), none]
  refine (DefPred.exists_option (DefPred.exists_option ((hL.and hZ).and hR'))).of_iff
    fun x ↦ ?_
  change (∃ t z, (t = ∑ i, (n i : ℝ) * x i + c ∧ z = 0) ∧ R t z) ↔ _
  constructor
  · rintro ⟨t, z, ⟨rfl, rfl⟩, h⟩
    exact h
  · intro h
    exact ⟨_, _, ⟨rfl, rfl⟩, h⟩

/-- Lemma `lem:lin`: `∑ i, n i * x i + c = 0` is definable. -/
theorem linear_eq (hS : S.ExpandsAdd) (n : α → ℤ) (c : ℝ) :
    S.DefPred fun x : α → ℝ ↦ ∑ i, (n i : ℝ) * x i + c = 0 :=
  linear_rel hS (R := fun s t ↦ s = t) (DefPred.eq 0 1) n c

/-- Lemma `lem:lin`: `∑ i, n i * x i + c < 0` is definable. -/
theorem linear_lt (hS : S.ExpandsAdd) (n : α → ℤ) (c : ℝ) :
    S.DefPred fun x : α → ℝ ↦ ∑ i, (n i : ℝ) * x i + c < 0 :=
  linear_rel hS (R := fun s t ↦ s < t) (DefPred.lt 0 1) n c

/-- Lemma `lem:lin`: `∑ i, n i * x i + c ≤ 0` is definable. -/
theorem linear_le (hS : S.ExpandsAdd) (n : α → ℤ) (c : ℝ) :
    S.DefPred fun x : α → ℝ ↦ ∑ i, (n i : ℝ) * x i + c ≤ 0 :=
  linear_rel hS (R := fun s t ↦ s ≤ t) (DefPred.le 0 1) n c

section Atoms

variable {β : Type} [Finite β]

/-- `x i < x j + x k` is definable: `∃ s, s = x j + x k ∧ x i < s`. -/
theorem lt_add (hS : S.ExpandsAdd) (i j k : β) :
    S.DefPred fun x : β → ℝ ↦ x i < x j + x k := by
  have hadd : S.DefPred fun x : Fin 3 → ℝ ↦ x 2 = x 0 + x 1 := hS.def_add
  refine ((hadd.reindex ![some j, some k, none]).and
    (DefPred.lt (some i) none)).exists_option.of_iff fun x ↦ ?_
  change (∃ s, s = x j + x k ∧ x i < s) ↔ _
  constructor
  · rintro ⟨s, rfl, h⟩
    exact h
  · intro h
    exact ⟨_, rfl, h⟩

/-- `c + x j ≤ x k` is definable: it is `¬ ∃ p, p = c ∧ x k < p + x j`. -/
theorem const_add_le (hS : S.ExpandsAdd) (c : ℝ) (j k : β) :
    S.DefPred fun x : β → ℝ ↦ c + x j ≤ x k := by
  refine ((DefPred.eq_const none c).and
    (lt_add hS (some k) none (some j))).exists_option.not.of_iff fun x ↦ ?_
  change (¬∃ p, p = c ∧ x k < p + x j) ↔ _
  constructor
  · intro h
    exact not_lt.1 fun h' ↦ h ⟨c, rfl, h'⟩
  · rintro h ⟨p, rfl, h'⟩
    exact not_lt.2 h h'

/-- `x k + x j ≤ c` is definable: it is `¬ ∃ p, p = c ∧ p < x k + x j`. -/
theorem add_le_const (hS : S.ExpandsAdd) (k j : β) (c : ℝ) :
    S.DefPred fun x : β → ℝ ↦ x k + x j ≤ c := by
  refine ((DefPred.eq_const none c).and
    (lt_add hS none (some k) (some j))).exists_option.not.of_iff fun x ↦ ?_
  change (¬∃ p, p = c ∧ p < x k + x j) ↔ _
  constructor
  · intro h
    exact not_lt.1 fun h' ↦ h ⟨c, rfl, h'⟩
  · rintro h ⟨p, rfl, h'⟩
    exact not_lt.2 h h'

/-- `|x i - x j| < x k` is definable. -/
theorem abs_sub_lt (hS : S.ExpandsAdd) (i j k : β) :
    S.DefPred fun x : β → ℝ ↦ |x i - x j| < x k :=
  ((lt_add hS i k j).and (lt_add hS j k i)).of_iff fun x ↦ by
    rw [abs_sub_lt_iff, sub_lt_iff_lt_add, sub_lt_iff_lt_add]

end Atoms

end DefStructure.DefPred

end FHW
