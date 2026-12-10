import FHW.Definability.Families

/-!
# `D_Σ` sets

Blueprint chapter `chap:dsigma` (`blueprint/src/chapters/dsigma.tex`).

Boxes `Q(a, b)` are written `univ.pi fun i ↦ Ioo (a i) (b i)`, fibres `A_x` are
`{t | Option.elim' t x ∈ A}` and projections `π(A)` are `{x | ∃ t, Option.elim' t x ∈ A}`.
-/

namespace FHW

open Set

/-- `X` witnesses that `A ⊆ ℝ^α` is `D_Σ` for `S` (Definition `def:dsigma`). -/
structure DefStructure.DSigmaWitness (S : DefStructure) {α : Type} (A : Set (α → ℝ))
    (X : ℝ → ℝ → Set (α → ℝ)) : Prop where
  /-- (Σ1) Each `X r s` is compact. -/
  isCompact : ∀ ⦃r s : ℝ⦄, 0 < r → 0 < s → IsCompact (X r s)
  /-- (Σ2) `X r s ⊆ X r' s'` whenever `0 < r ≤ r'` and `0 < s' ≤ s`. -/
  mono : ∀ ⦃r r' s s' : ℝ⦄, 0 < r → r ≤ r' → 0 < s' → s' ≤ s → X r s ⊆ X r' s'
  /-- (Σ3) `A` is the union of the family. -/
  eq_iUnion : A = ⋃ r > 0, ⋃ s > 0, X r s
  /-- (Σ4) The family is definable. -/
  def_family : S.Def {w : α ⊕ Fin 2 → ℝ |
    0 < w (.inr 0) ∧ 0 < w (.inr 1) ∧ w ∘ Sum.inl ∈ X (w (.inr 0)) (w (.inr 1))}

/-- `A ⊆ ℝ^α` is `D_Σ` for `S` (Definition `def:dsigma`). -/
def DefStructure.IsDSigma (S : DefStructure) {α : Type} (A : Set (α → ℝ)) : Prop :=
  ∃ X : ℝ → ℝ → Set (α → ℝ), S.DSigmaWitness A X

/-- `E ⊆ ℝ` is `D_Σ` for `S` (Definition `def:dsigma-real`): the union of a definable monotone
two-parameter family of compact sets. -/
def DefStructure.IsDSigmaReal (S : DefStructure) (E : Set ℝ) : Prop :=
  ∃ X : ℝ → ℝ → Set ℝ, S.DefFamily₂ X ∧ FamilyMonotone₂ X ∧
    (∀ ⦃r s : ℝ⦄, 0 < r → 0 < s → IsCompact (X r s)) ∧ E = ⋃ r > 0, ⋃ s > 0, X r s

namespace DefStructure.IsDSigma

variable {S : DefStructure} {α β : Type}

/-- Lemma `lem:dsigma-fsigma`: if `X` witnesses that `A` is `D_Σ`, then `A` is the countable union
of the closed sets `X (n + 1) (1 / (n + 1))`. -/
theorem eq_iUnion_closed {A : Set (α → ℝ)} {X : ℝ → ℝ → Set (α → ℝ)}
    (hX : S.DSigmaWitness A X) :
    A = ⋃ n : ℕ, X (n + 1) (1 / (n + 1)) ∧ ∀ n : ℕ, IsClosed (X (n + 1) (1 / (n + 1))) := by
  sorry

/-- Lemma `lem:dsigma-box`: the intersection of a `D_Σ` set with a box `Q(a, b)` is `D_Σ`. -/
theorem inter_box [Finite α] (hS : S.ExpandsAdd) {A : Set (α → ℝ)} (hA : S.IsDSigma A)
    (a b : α → ℝ) : S.IsDSigma (A ∩ univ.pi fun i ↦ Ioo (a i) (b i)) := by
  sorry

/-- Lemma `lem:dsigma-proj`: the projection `π(A) ⊆ ℝ^α` of a `D_Σ` set `A ⊆ ℝ^(Option α)` is
`D_Σ`. -/
theorem proj [Finite α] {A : Set (Option α → ℝ)} (hA : S.IsDSigma A) :
    S.IsDSigma {x : α → ℝ | ∃ t : ℝ, Option.elim' t x ∈ A} := by
  sorry

/-- Lemma `lem:dsigma-fibre`: the fibre `A_x ⊆ ℝ` of a `D_Σ` set `A ⊆ ℝ^(Option α)` is `D_Σ`. -/
theorem fibre [Finite α] {A : Set (Option α → ℝ)} (hA : S.IsDSigma A) (x : α → ℝ) :
    S.IsDSigmaReal {t : ℝ | Option.elim' t x ∈ A} := by
  sorry

/-- Lemma `lem:dsigma-equiv`: `D_Σ` sets are preserved by a change of index type
`e : α ≃ β`. -/
theorem comp_equiv [Finite α] [Finite β] (e : α ≃ β) {A : Set (β → ℝ)} (hA : S.IsDSigma A) :
    S.IsDSigma {x : α → ℝ | x ∘ e.symm ∈ A} := by
  sorry

end DefStructure.IsDSigma

end FHW
