import FHW.Analysis.Gaps
import FHW.Definability.DenseOmega
import FHW.Definability.Families

/-!
# Monotone families of nowhere dense sets

Blueprint chapter `chap:sbct-one` (`blueprint/src/chapters/sbct-one-dim.tex`), following
Section 3 of Hieronymi–Walsberg.

A one-parameter family is a map `A : ℝ → Set ℝ` with union `⋃ t > 0, A t`; see
`FHW.Definability.Families`.
-/

namespace FHW

open Set

/-- The chain order `≺_A` of a one-parameter family `A` (Definition `def:chain-prec`). -/
def chainPrec (A : ℝ → Set ℝ) (e e' : ℝ) : Prop :=
  e ∈ ⋃ t > 0, A t ∧ e' ∈ ⋃ t > 0, A t ∧
    ((∃ t > 0, e ∈ A t ∧ e' ∉ A t) ∨ ((∀ t > 0, (e ∈ A t ↔ e' ∈ A t)) ∧ e < e'))

/-- Lemma `lem:chain-order`: for a monotone family of finite sets with infinite union, the chain
order is an ω-order on the union. -/
theorem isOmegaOrder_chainPrec {A : ℝ → Set ℝ}
    (hmono : FamilyIncreasing A ∨ FamilyDecreasing A) (hfin : ∀ t > 0, (A t).Finite)
    (hinf : (⋃ t > 0, A t).Infinite) : IsOmegaOrder (⋃ t > 0, A t) (chainPrec A) := by
  sorry

namespace DefStructure

variable {S : DefStructure}

/-- Lemma `lem:chain-def`: the union of a definable family is definable. -/
theorem def_iUnion_family {A : ℝ → Set ℝ} (hA : S.DefFamily A) :
    S.Def {x : Fin 1 → ℝ | x 0 ∈ ⋃ t > 0, A t} := by
  sorry

/-- Lemma `lem:chain-def`: the chain order of a definable family is definable. -/
theorem def_chainPrec {A : ℝ → Set ℝ} (hA : S.DefFamily A) :
    S.Def {x : Fin 2 → ℝ | chainPrec A (x 0) (x 1)} := by
  sorry

/-- Lemma `lem:finite-family` (Hieronymi–Walsberg, Lemma 3.1): under `NoDense(S)`, the union of a
definable monotone family of finite sets is nowhere dense. -/
theorem isNowhereDense_iUnion_of_finite (hND : S.NoDenseOmega) {A : ℝ → Set ℝ}
    (hA : S.DefFamily A) (hmono : FamilyIncreasing A ∨ FamilyDecreasing A)
    (hfin : ∀ t > 0, (A t).Finite) : IsNowhereDense (⋃ t > 0, A t) := by
  sorry

/-- Lemma `lem:dichotomy` (Hieronymi–Walsberg, Lemma 3.2): if `S` expands `(ℝ, <, +)`, then every
definable bounded nowhere dense subset of `ℝ` is finite, or there is a definable `L ⊆ (0, ∞)` such
that `L ∩ [δ, ∞)` is finite and `L ∩ (0, δ)` is nonempty for every `δ > 0`. -/
theorem dichotomy (hS : S.ExpandsAdd) :
    (∀ X : Set ℝ, Bornology.IsBounded X → IsNowhereDense X →
        S.Def {x : Fin 1 → ℝ | x 0 ∈ X} → X.Finite) ∨
      ∃ L : Set ℝ, L ⊆ Ioi 0 ∧ S.Def {x : Fin 1 → ℝ | x 0 ∈ L} ∧
        ∀ δ > 0, (L ∩ Ici δ).Finite ∧ (L ∩ Ioo 0 δ).Nonempty := by
  sorry

/-- Lemma `lem:net-family`: a definable family of compact nowhere dense sets `K t` has a
definable family of finite `t`-nets `B t ⊆ K t`. -/
theorem exists_net_family (hS : S.ExpandsAdd) {K : ℝ → Set ℝ} (hK : S.DefFamily K)
    (hcpt : ∀ t > 0, IsCompact (K t)) (hnd : ∀ t > 0, IsNowhereDense (K t)) :
    ∃ B : ℝ → Set ℝ, S.DefFamily B ∧
      ∀ t > 0, B t ⊆ K t ∧ (B t).Finite ∧ ∀ x ∈ K t, ∃ e ∈ B t, |x - e| < t := by
  sorry

/-- Lemma `lem:decreasing-nd` (Hieronymi–Walsberg, Lemma 3.3): the union of a definable
decreasing family of nowhere dense sets is nowhere dense. -/
theorem isNowhereDense_iUnion_of_decreasing (hS : S.ExpandsAdd) (hND : S.NoDenseOmega)
    {A : ℝ → Set ℝ} (hA : S.DefFamily A) (hdec : FamilyDecreasing A)
    (hnd : ∀ t > 0, IsNowhereDense (A t)) : IsNowhereDense (⋃ t > 0, A t) := by
  sorry

/-- Lemma `lem:increasing-nd` (Hieronymi–Walsberg, Lemma 3.3): the union of a definable
increasing family of nowhere dense sets is nowhere dense. -/
theorem isNowhereDense_iUnion_of_increasing (hS : S.ExpandsAdd) (hND : S.NoDenseOmega)
    {A : ℝ → Set ℝ} (hA : S.DefFamily A) (hinc : FamilyIncreasing A)
    (hnd : ∀ t > 0, IsNowhereDense (A t)) : IsNowhereDense (⋃ t > 0, A t) := by
  sorry

/-- Lemma `lem:two-param-nd` (Hieronymi–Walsberg, Lemma 3.4; FHW, Fact 3.4): the union of a
definable monotone two-parameter family of nowhere dense sets is nowhere dense. -/
theorem isNowhereDense_iUnion₂ (hS : S.ExpandsAdd) (hND : S.NoDenseOmega)
    {X : ℝ → ℝ → Set ℝ} (hX : S.DefFamily₂ X) (hmono : FamilyMonotone₂ X)
    (hnd : ∀ r > 0, ∀ s > 0, IsNowhereDense (X r s)) :
    IsNowhereDense (⋃ r > 0, ⋃ s > 0, X r s) := by
  sorry

end DefStructure

end FHW
