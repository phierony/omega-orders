import FHW.Definability.Structure
import FHW.Order.OmegaOrder
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fin.VecNotation

/-!
# Definability toolkit

Blueprint chapter `chap:toolkit` (`blueprint/src/chapters/toolkit.tex`).
-/

namespace FHW

namespace DefStructure

open Set

variable (S : DefStructure)

/-- A predicate `P` on `ℝ^α` is *definable* if `{x | P x}` is (Definition `def:defpred`). -/
def DefPred {α : Type} (P : (α → ℝ) → Prop) : Prop :=
  S.Def {x | P x}

variable {S} {α β : Type} [Finite α] [Finite β]

namespace DefPred

/-- Definability of a predicate depends only on the predicate up to equivalence. -/
protected theorem of_iff {γ : Type} {P Q : (γ → ℝ) → Prop} (hP : S.DefPred P)
    (h : ∀ x, P x ↔ Q x) : S.DefPred Q := by
  obtain rfl : P = Q := funext fun x ↦ propext (h x)
  exact hP

/-! ### Lemma `lem:dp-bool`: Boolean combinations -/

protected theorem true : S.DefPred fun _ : α → ℝ ↦ True := by
  have h := S.def_compl (S.def_empty (α := α))
  rw [Set.compl_empty] at h
  exact h

protected theorem false : S.DefPred fun _ : α → ℝ ↦ False :=
  S.def_empty

protected theorem and {P Q : (α → ℝ) → Prop} (hP : S.DefPred P) (hQ : S.DefPred Q) :
    S.DefPred fun x ↦ P x ∧ Q x :=
  S.def_inter hP hQ

protected theorem not {P : (α → ℝ) → Prop} (hP : S.DefPred P) : S.DefPred fun x ↦ ¬P x :=
  S.def_compl hP

protected theorem or {P Q : (α → ℝ) → Prop} (hP : S.DefPred P) (hQ : S.DefPred Q) :
    S.DefPred fun x ↦ P x ∨ Q x :=
  (hP.not.and hQ.not).not.of_iff fun _ ↦ by tauto

protected theorem imp {P Q : (α → ℝ) → Prop} (hP : S.DefPred P) (hQ : S.DefPred Q) :
    S.DefPred fun x ↦ P x → Q x :=
  (hP.not.or hQ).of_iff fun _ ↦ by tauto

protected theorem iff {P Q : (α → ℝ) → Prop} (hP : S.DefPred P) (hQ : S.DefPred Q) :
    S.DefPred fun x ↦ P x ↔ Q x :=
  ((hP.imp hQ).and (hQ.imp hP)).of_iff fun _ ↦ iff_def.symm

/-! ### Reindexing and quantifiers -/

/-- Lemma `lem:dp-reindex`. -/
protected theorem reindex {P : (α → ℝ) → Prop} (σ : α → β) (hP : S.DefPred P) :
    S.DefPred fun x : β → ℝ ↦ P (x ∘ σ) :=
  S.def_reindex σ hP

/-- Lemma `lem:dp-exists`: `∃` over the new variable `none : Option α`. -/
protected theorem exists_option {P : (Option α → ℝ) → Prop} (hP : S.DefPred P) :
    S.DefPred fun x : α → ℝ ↦ ∃ t : ℝ, P (Option.elim' t x) :=
  S.def_exists hP

/-- Lemma `lem:dp-forall`: `∀` over the new variable `none : Option α`. -/
protected theorem forall_option {P : (Option α → ℝ) → Prop} (hP : S.DefPred P) :
    S.DefPred fun x : α → ℝ ↦ ∀ t : ℝ, P (Option.elim' t x) :=
  (DefPred.exists_option hP.not).not.of_iff fun _ ↦ Classical.not_exists_not

/-- `∃` over a tuple of new variables, by induction on the finite type `δ` of the tuple. -/
private theorem exists_sum_aux (δ : Type) [Finite δ] (γ : Type) [Finite γ]
    (P : (γ ⊕ δ → ℝ) → Prop) (hP : S.DefPred P) :
    S.DefPred fun x : γ → ℝ ↦ ∃ z : δ → ℝ, P (Sum.elim x z) := by
  refine Finite.induction_empty_option
    (P := fun δ : Type ↦ ∀ [Finite δ] (γ : Type) [Finite γ] (P : (γ ⊕ δ → ℝ) → Prop),
      S.DefPred P → S.DefPred fun x : γ → ℝ ↦ ∃ z : δ → ℝ, P (Sum.elim x z))
    ?_ ?_ ?_ δ γ P hP
  · -- invariance under equivalences `e : δ₁ ≃ δ₂`
    intro δ₁ δ₂ e ih _ γ' _ Q hQ
    have : Finite δ₁ := Finite.of_equiv δ₂ e.symm
    have h := ih γ' _ (hQ.reindex (Sum.map id e.symm : γ' ⊕ δ₂ → γ' ⊕ δ₁))
    refine h.of_iff fun x ↦ ?_
    simp only [Sum.elim_comp_map, Function.comp_id]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨_, hz⟩
    · rintro ⟨z, hz⟩
      refine ⟨z ∘ e, ?_⟩
      have hz' : (z ∘ e) ∘ e.symm = z := by
        ext j
        simp
      rwa [hz']
  · -- the empty tuple
    intro _ γ' _ Q hQ
    refine (hQ.reindex (Sum.elim id PEmpty.elim)).of_iff fun x ↦
      ⟨fun hx ↦ ⟨PEmpty.elim, ?_⟩, ?_⟩
    · convert hx using 1
      funext w
      rcases w with i | j
      · rfl
      · exact j.elim
    · rintro ⟨z, hz⟩
      convert hz using 1
      funext w
      rcases w with i | j
      · rfl
      · exact j.elim
  · -- one more variable: `Option δ₁`
    intro δ₁ _ ih _ γ' _ Q hQ
    have h := ih γ' _ (DefPred.exists_option (hQ.reindex
      (Sum.elim (fun i ↦ some (Sum.inl i)) (Option.map Sum.inr) :
        γ' ⊕ Option δ₁ → Option (γ' ⊕ δ₁))))
    refine h.of_iff fun x ↦ ?_
    have key : ∀ (z : δ₁ → ℝ) (t : ℝ),
        Option.elim' t (Sum.elim x z) ∘ (Sum.elim (fun i ↦ some (Sum.inl i)) (Option.map Sum.inr) :
          γ' ⊕ Option δ₁ → Option (γ' ⊕ δ₁)) = Sum.elim x (Option.elim' t z) := by
      intro z t
      funext w
      rcases w with i | (_ | j) <;> rfl
    simp only [key]
    constructor
    · rintro ⟨z, t, hz⟩
      exact ⟨_, hz⟩
    · rintro ⟨z, hz⟩
      refine ⟨z ∘ some, z none, ?_⟩
      have hz' : Option.elim' (z none) (z ∘ some) = z := by
        funext o
        cases o <;> rfl
      rwa [hz']

/-- Lemma `lem:dp-exists-tuple`: `∃` over a tuple of new variables indexed by `β`. -/
protected theorem exists_sum {P : (α ⊕ β → ℝ) → Prop} (hP : S.DefPred P) :
    S.DefPred fun x : α → ℝ ↦ ∃ z : β → ℝ, P (Sum.elim x z) :=
  exists_sum_aux β α P hP

/-- Lemma `lem:dp-forall-tuple`: `∀` over a tuple of new variables indexed by `β`. -/
protected theorem forall_sum {P : (α ⊕ β → ℝ) → Prop} (hP : S.DefPred P) :
    S.DefPred fun x : α → ℝ ↦ ∀ z : β → ℝ, P (Sum.elim x z) :=
  (DefPred.exists_sum hP.not).not.of_iff fun _ ↦ Classical.not_exists_not

/-- Finite conjunctions, by induction on the finite index type. -/
private theorem forall_finite_aux (ι : Type*) [Finite ι] (P : ι → (α → ℝ) → Prop)
    (hP : ∀ i, S.DefPred (P i)) : S.DefPred fun x ↦ ∀ i, P i x := by
  refine Finite.induction_empty_option
    (P := fun ι ↦ ∀ P : ι → (α → ℝ) → Prop, (∀ i, S.DefPred (P i)) →
      S.DefPred fun x ↦ ∀ i, P i x)
    ?_ ?_ ?_ ι P hP
  · intro ι₁ ι₂ e ih Q hQ
    refine (ih (fun i ↦ Q (e i)) fun i ↦ hQ _).of_iff fun x ↦ ?_
    exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h _⟩
  · intro Q _
    exact DefPred.of_iff DefPred.true fun x ↦ ⟨fun _ i ↦ i.elim, fun _ ↦ trivial⟩
  · intro ι₁ _ ih Q hQ
    refine ((ih (fun i ↦ Q (some i)) fun i ↦ hQ _).and (hQ none)).of_iff fun x ↦ ?_
    rw [Option.forall, and_comm]

/-- Lemma `lem:dp-finite`: finite conjunctions. -/
protected theorem forall_finite {ι : Type*} [Finite ι] {P : ι → (α → ℝ) → Prop}
    (hP : ∀ i, S.DefPred (P i)) : S.DefPred fun x ↦ ∀ i, P i x :=
  forall_finite_aux ι P hP

/-- Lemma `lem:dp-finite`: finite disjunctions. -/
protected theorem exists_finite {ι : Type*} [Finite ι] {P : ι → (α → ℝ) → Prop}
    (hP : ∀ i, S.DefPred (P i)) : S.DefPred fun x ↦ ∃ i, P i x :=
  (DefPred.forall_finite fun i ↦ (hP i).not).not.of_iff fun _ ↦ Classical.not_forall_not

/-! ### Lemma `lem:dp-order`: order atoms -/

protected theorem lt (i j : α) : S.DefPred fun x : α → ℝ ↦ x i < x j := by
  have h : S.DefPred fun x : Fin 2 → ℝ ↦ x 0 < x 1 := S.def_lt
  exact (h.reindex ![i, j]).of_iff fun _ ↦ Iff.rfl

protected theorem le (i j : α) : S.DefPred fun x : α → ℝ ↦ x i ≤ x j :=
  (DefPred.lt j i).not.of_iff fun _ ↦ not_lt

protected theorem eq (i j : α) : S.DefPred fun x : α → ℝ ↦ x i = x j :=
  ((DefPred.le i j).and (DefPred.le j i)).of_iff fun _ ↦ le_antisymm_iff.symm

protected theorem eq_const (i : α) (a : ℝ) : S.DefPred fun x : α → ℝ ↦ x i = a := by
  have h : S.DefPred fun x : Fin 1 → ℝ ↦ x 0 = a := S.def_const a
  exact (h.reindex fun _ ↦ i).of_iff fun _ ↦ Iff.rfl

/-- Order atoms with a parameter: `a < x i`, as `∃ t, t = a ∧ t < x i`. -/
protected theorem const_lt (a : ℝ) (i : α) : S.DefPred fun x : α → ℝ ↦ a < x i := by
  refine ((DefPred.eq_const none a).and (DefPred.lt none (some i))).exists_option.of_iff
    fun x ↦ ?_
  change (∃ t, t = a ∧ t < x i) ↔ a < x i
  constructor
  · rintro ⟨t, rfl, h⟩
    exact h
  · intro h
    exact ⟨a, rfl, h⟩

/-- Order atoms with a parameter: `x i < a`, as `∃ t, t = a ∧ x i < t`. -/
protected theorem lt_const (i : α) (a : ℝ) : S.DefPred fun x : α → ℝ ↦ x i < a := by
  refine ((DefPred.eq_const none a).and (DefPred.lt (some i) none)).exists_option.of_iff
    fun x ↦ ?_
  change (∃ t, t = a ∧ x i < t) ↔ x i < a
  constructor
  · rintro ⟨t, rfl, h⟩
    exact h
  · intro h
    exact ⟨a, rfl, h⟩

/-- Lemma `lem:dp-param`: substituting parameters `a` for the variables indexed by `β`. -/
protected theorem subst_sum {P : (α ⊕ β → ℝ) → Prop} (hP : S.DefPred P) (a : β → ℝ) :
    S.DefPred fun x : α → ℝ ↦ P (Sum.elim x a) := by
  have h : S.DefPred fun w : α ⊕ β → ℝ ↦ (∀ j, w (Sum.inr j) = a j) ∧ P w :=
    (DefPred.forall_finite fun j ↦ DefPred.eq_const (Sum.inr j) (a j)).and hP
  refine (DefPred.exists_sum h).of_iff fun x ↦ ?_
  simp only [Sum.elim_inr]
  constructor
  · rintro ⟨z, hz, hP⟩
    rwa [show z = a from funext hz] at hP
  · intro hP
    exact ⟨a, fun _ ↦ rfl, hP⟩

/-! ### Lemma `lem:dp-data`: atoms from `D` and `≺` -/

protected theorem mem {D : Set ℝ} (hD : S.Def {x : Fin 1 → ℝ | x 0 ∈ D}) (i : α) :
    S.DefPred fun x : α → ℝ ↦ x i ∈ D := by
  have h : S.DefPred fun x : Fin 1 → ℝ ↦ x 0 ∈ D := hD
  exact (h.reindex fun _ ↦ i).of_iff fun _ ↦ Iff.rfl

protected theorem prec {prec : ℝ → ℝ → Prop} (hprec : S.Def {x : Fin 2 → ℝ | prec (x 0) (x 1)})
    (i j : α) : S.DefPred fun x : α → ℝ ↦ prec (x i) (x j) := by
  have h : S.DefPred fun x : Fin 2 → ℝ ↦ prec (x 0) (x 1) := hprec
  exact (h.reindex ![i, j]).of_iff fun _ ↦ Iff.rfl

protected theorem preceq {D : Set ℝ} {prec : ℝ → ℝ → Prop}
    (hD : S.Def {x : Fin 1 → ℝ | x 0 ∈ D}) (hprec : S.Def {x : Fin 2 → ℝ | prec (x 0) (x 1)})
    (i j : α) : S.DefPred fun x : α → ℝ ↦ Preceq D prec (x i) (x j) :=
  ((DefPred.prec hprec i j).or ((DefPred.eq i j).and (DefPred.mem hD j))).of_iff
    fun _ ↦ Iff.rfl

/-- Lemma `lem:dp-graph`: the graph atom. -/
protected theorem graph {D : Set ℝ} {g : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hg : S.Def {x : Fin 5 → ℝ | x 3 ∈ D ∧ x 4 = g (x 0) (x 1) (x 2) (x 3)}) (i j k l p : α) :
    S.DefPred fun x : α → ℝ ↦ x p ∈ D ∧ x l = g (x i) (x j) (x k) (x p) := by
  have h : S.DefPred fun x : Fin 5 → ℝ ↦ x 3 ∈ D ∧ x 4 = g (x 0) (x 1) (x 2) (x 3) := hg
  exact (h.reindex ![i, j, k, p, l]).of_iff fun _ ↦ Iff.rfl

/-! ### Lemma `lem:def-lub`: suprema and infima -/

omit [Finite α] in
/-- Reindexing `snoc(y, t)` along `Option.map some` gives `snoc(y ∘ some, t)`. -/
private theorem elim'_comp_map_some (t : ℝ) (y : Option α → ℝ) :
    Option.elim' t y ∘ Option.map some = Option.elim' t (y ∘ some) := by
  funext i
  cases i <;> rfl

/-- Lemma `lem:def-lub`, suprema: for a definable predicate `P` on `ℝ^(Option α)`, the predicate
`IsLUB S_x s` of `snoc(x, s)` is definable, where `S_x = {t | P (snoc(x, t))}`. -/
protected theorem isLUB {P : (Option α → ℝ) → Prop} (hP : S.DefPred P) :
    S.DefPred fun y : Option α → ℝ ↦ IsLUB {t | P (Option.elim' t (y ∘ some))} (y none) := by
  have hub : S.DefPred fun y : Option α → ℝ ↦
      y none ∈ upperBounds {t | P (Option.elim' t (y ∘ some))} := by
    refine ((hP.reindex (Option.map some)).imp (DefPred.le none (some none))).forall_option.of_iff
      fun y ↦ ?_
    simp only [elim'_comp_map_some]
    rfl
  refine (hub.and ((hub.reindex (Option.map some)).imp
    (DefPred.le (some none) none)).forall_option).of_iff fun y ↦ ?_
  simp only [elim'_comp_map_some]
  rfl

/-- Lemma `lem:def-lub`, infima: the predicate `IsGLB S_x s` of `snoc(x, s)` is definable. -/
protected theorem isGLB {P : (Option α → ℝ) → Prop} (hP : S.DefPred P) :
    S.DefPred fun y : Option α → ℝ ↦ IsGLB {t | P (Option.elim' t (y ∘ some))} (y none) := by
  have hlb : S.DefPred fun y : Option α → ℝ ↦
      y none ∈ lowerBounds {t | P (Option.elim' t (y ∘ some))} := by
    refine ((hP.reindex (Option.map some)).imp (DefPred.le (some none) none)).forall_option.of_iff
      fun y ↦ ?_
    simp only [elim'_comp_map_some]
    rfl
  refine (hlb.and ((hlb.reindex (Option.map some)).imp
    (DefPred.le none (some none))).forall_option).of_iff fun y ↦ ?_
  simp only [elim'_comp_map_some]
  rfl

end DefPred

end DefStructure

end FHW
