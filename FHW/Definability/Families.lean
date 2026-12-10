import FHW.Definability.Additive
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Definable families

Blueprint chapter `chap:families` (`blueprint/src/chapters/families.tex`).

A one-parameter family is a map `A : ℝ → Set ℝ`; only the members `A t` with `t > 0` matter,
and its union is `⋃ t > 0, A t`. A two-parameter family is a map `X : ℝ → ℝ → Set ℝ`, with union
`⋃ r > 0, ⋃ s > 0, X r s`.
-/

namespace FHW

open Set

/-- A one-parameter family `A` is definable (Definition `def:family`):
`{x ∈ ℝ² | 0 < x₁ ∧ x₀ ∈ A x₁}` is definable. -/
def DefStructure.DefFamily (S : DefStructure) (A : ℝ → Set ℝ) : Prop :=
  S.Def {x : Fin 2 → ℝ | 0 < x 1 ∧ x 0 ∈ A (x 1)}

/-- A two-parameter family `X` is definable (Definition `def:family`):
`{x ∈ ℝ³ | 0 < x₁ ∧ 0 < x₂ ∧ x₀ ∈ X x₁ x₂}` is definable. -/
def DefStructure.DefFamily₂ (S : DefStructure) (X : ℝ → ℝ → Set ℝ) : Prop :=
  S.Def {x : Fin 3 → ℝ | 0 < x 1 ∧ 0 < x 2 ∧ x 0 ∈ X (x 1) (x 2)}

/-- A one-parameter family is increasing (Definition `def:family`). -/
def FamilyIncreasing (A : ℝ → Set ℝ) : Prop :=
  ∀ ⦃t t' : ℝ⦄, 0 < t → t ≤ t' → A t ⊆ A t'

/-- A one-parameter family is decreasing (Definition `def:family`). -/
def FamilyDecreasing (A : ℝ → Set ℝ) : Prop :=
  ∀ ⦃t t' : ℝ⦄, 0 < t → t ≤ t' → A t' ⊆ A t

/-- A two-parameter family is monotone (Definition `def:family`): larger in `r`, smaller in
`s`. -/
def FamilyMonotone₂ (X : ℝ → ℝ → Set ℝ) : Prop :=
  ∀ ⦃r r' s s' : ℝ⦄, 0 < r → r ≤ r' → 0 < s' → s' ≤ s → X r s ⊆ X r' s'

variable {S : DefStructure}

/-- Lemma `lem:family-ops` (1): a member `A t`, `t > 0`, of a definable family is definable. -/
theorem DefStructure.DefFamily.def_mem {A : ℝ → Set ℝ} (hA : S.DefFamily A) {t : ℝ}
    (ht : 0 < t) : S.Def {x : Fin 1 → ℝ | x 0 ∈ A t} := by
  have h : S.DefPred fun x : Fin 2 → ℝ ↦ 0 < x 1 ∧ x 0 ∈ A (x 1) := hA
  have h' := (h.reindex (![Sum.inl 0, Sum.inr 0] : Fin 2 → Fin 1 ⊕ Fin 1)).subst_sum
    (fun _ ↦ t)
  exact DefStructure.DefPred.of_iff h' fun x ↦ ⟨fun hx ↦ hx.2, fun hx ↦ ⟨ht, hx⟩⟩

/-- Lemma `lem:family-ops` (2): fixing the first parameter `r > 0` of a definable two-parameter
family gives a definable one-parameter family. -/
theorem DefStructure.DefFamily₂.fix {X : ℝ → ℝ → Set ℝ} (hX : S.DefFamily₂ X) {r : ℝ}
    (hr : 0 < r) : S.DefFamily (X r) := by
  have h : S.DefPred fun x : Fin 3 → ℝ ↦ 0 < x 1 ∧ 0 < x 2 ∧ x 0 ∈ X (x 1) (x 2) := hX
  have h' := (h.reindex (![Sum.inl 0, Sum.inr 0, Sum.inl 1] : Fin 3 → Fin 2 ⊕ Fin 1)).subst_sum
    (fun _ ↦ r)
  exact DefStructure.DefPred.of_iff h' fun x ↦ ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hr, hx⟩⟩

/-- Lemma `lem:family-ops` (3): `r ↦ ⋃ s > 0, X r s` is a definable one-parameter family. -/
theorem DefStructure.DefFamily₂.iUnion {X : ℝ → ℝ → Set ℝ} (hX : S.DefFamily₂ X) :
    S.DefFamily fun r ↦ ⋃ s > 0, X r s := by
  have h : S.DefPred fun x : Fin 3 → ℝ ↦ 0 < x 1 ∧ 0 < x 2 ∧ x 0 ∈ X (x 1) (x 2) := hX
  refine DefStructure.DefPred.of_iff
    (h.reindex (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).exists_option fun x ↦ ?_
  change (∃ s, 0 < x 1 ∧ 0 < s ∧ x 0 ∈ X (x 1) s) ↔ 0 < x 1 ∧ x 0 ∈ ⋃ s > 0, X (x 1) s
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, h1, hs, hx⟩
    exact ⟨h1, s, hs, hx⟩
  · rintro ⟨h1, s, hs, hx⟩
    exact ⟨s, h1, hs, hx⟩

/-- Lemma `lem:family-ops` (4): `t ↦ A t ∩ (u, v)` is a definable one-parameter family. -/
theorem DefStructure.DefFamily.inter_Ioo {A : ℝ → Set ℝ} (hA : S.DefFamily A) (u v : ℝ) :
    S.DefFamily fun t ↦ A t ∩ Ioo u v := by
  have h : S.DefPred fun x : Fin 2 → ℝ ↦ 0 < x 1 ∧ x 0 ∈ A (x 1) := hA
  refine DefStructure.DefPred.of_iff (h.and ((DefStructure.DefPred.const_lt u (0 : Fin 2)).and
    (DefStructure.DefPred.lt_const (0 : Fin 2) v))) fun x ↦ ?_
  change ((0 < x 1 ∧ x 0 ∈ A (x 1)) ∧ u < x 0 ∧ x 0 < v) ↔
    0 < x 1 ∧ x 0 ∈ A (x 1) ∧ x 0 ∈ Ioo u v
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, h3, h4⟩⟩

/-- Lemma `lem:closure-family`: `t ↦ closure (A t)` is a definable one-parameter family. -/
theorem DefStructure.DefFamily.closure (hS : S.ExpandsAdd) {A : ℝ → Set ℝ}
    (hA : S.DefFamily A) : S.DefFamily fun t ↦ _root_.closure (A t) := by
  have h : S.DefPred fun x : Fin 2 → ℝ ↦ 0 < x 1 ∧ x 0 ∈ A (x 1) := hA
  -- `z ∈ closure (A t)` iff `∀ ε > 0, ∃ y, y ∈ A t ∧ |y - z| < ε`; in `Option (Option (Fin 2))`,
  -- `none` is `y`, `some none` is `ε` and `some (some 0)`, `some (some 1)` are `z`, `t`
  have hmem := h.reindex (![none, some (some 1)] : Fin 2 → Option (Option (Fin 2)))
  have habs := DefStructure.DefPred.abs_sub_lt hS (none : Option (Option (Fin 2)))
    (some (some 0)) (some none)
  have hε := DefStructure.DefPred.const_lt (S := S) (0 : ℝ) (none : Option (Fin 2))
  refine DefStructure.DefPred.of_iff ((DefStructure.DefPred.const_lt (0 : ℝ) (1 : Fin 2)).and
    (hε.imp (hmem.and habs).exists_option).forall_option) fun x ↦ ?_
  change (0 < x 1 ∧ ∀ ε, 0 < ε → ∃ y, (0 < x 1 ∧ y ∈ A (x 1)) ∧ |y - x 0| < ε) ↔
    0 < x 1 ∧ x 0 ∈ _root_.closure (A (x 1))
  rw [Real.mem_closure_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ε hε ↦ ?_⟩
    obtain ⟨y, ⟨-, hy⟩, hyx⟩ := h2 ε hε
    exact ⟨y, hy, hyx⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ε hε ↦ ?_⟩
    obtain ⟨y, hy, hyx⟩ := h2 ε hε
    exact ⟨y, ⟨h1, hy⟩, hyx⟩

/-- Lemma `lem:closure-family`: the closure of a definable subset of `ℝ` is definable. -/
theorem DefStructure.def_closure (hS : S.ExpandsAdd) {X : Set ℝ}
    (hX : S.Def {x : Fin 1 → ℝ | x 0 ∈ X}) : S.Def {x : Fin 1 → ℝ | x 0 ∈ closure X} := by
  have hX' : S.DefFamily fun _ ↦ X := by
    have h : S.DefPred fun x : Fin 1 → ℝ ↦ x 0 ∈ X := hX
    exact DefStructure.DefPred.of_iff ((DefStructure.DefPred.const_lt (0 : ℝ) (1 : Fin 2)).and
      (h.reindex (![0] : Fin 1 → Fin 2))) fun x ↦ Iff.rfl
  exact (hX'.closure hS).def_mem one_pos

end FHW
