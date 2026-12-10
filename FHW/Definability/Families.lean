import FHW.Definability.Additive
import Mathlib.Topology.MetricSpace.Pseudo.Defs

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
  sorry

/-- Lemma `lem:family-ops` (2): fixing the first parameter `r > 0` of a definable two-parameter
family gives a definable one-parameter family. -/
theorem DefStructure.DefFamily₂.fix {X : ℝ → ℝ → Set ℝ} (hX : S.DefFamily₂ X) {r : ℝ}
    (hr : 0 < r) : S.DefFamily (X r) := by
  sorry

/-- Lemma `lem:family-ops` (3): `r ↦ ⋃ s > 0, X r s` is a definable one-parameter family. -/
theorem DefStructure.DefFamily₂.iUnion {X : ℝ → ℝ → Set ℝ} (hX : S.DefFamily₂ X) :
    S.DefFamily fun r ↦ ⋃ s > 0, X r s := by
  sorry

/-- Lemma `lem:family-ops` (4): `t ↦ A t ∩ (u, v)` is a definable one-parameter family. -/
theorem DefStructure.DefFamily.inter_Ioo {A : ℝ → Set ℝ} (hA : S.DefFamily A) (u v : ℝ) :
    S.DefFamily fun t ↦ A t ∩ Ioo u v := by
  sorry

/-- Lemma `lem:closure-family`: `t ↦ closure (A t)` is a definable one-parameter family. -/
theorem DefStructure.DefFamily.closure (hS : S.ExpandsAdd) {A : ℝ → Set ℝ}
    (hA : S.DefFamily A) : S.DefFamily fun t ↦ _root_.closure (A t) := by
  sorry

/-- Lemma `lem:closure-family`: the closure of a definable subset of `ℝ` is definable. -/
theorem DefStructure.def_closure (hS : S.ExpandsAdd) {X : Set ℝ}
    (hX : S.Def {x : Fin 1 → ℝ | x 0 ∈ X}) : S.Def {x : Fin 1 → ℝ | x 0 ∈ closure X} := by
  sorry

end FHW
