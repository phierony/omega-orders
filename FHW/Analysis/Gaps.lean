import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Separated sets, gaps and endpoints

Blueprint chapter `chap:gaps` (`blueprint/src/chapters/gaps.tex`).
-/

namespace FHW

open Set

/-- Lemma `lem:sep-finite`: a bounded set whose distinct points are at distance at least
`δ > 0` from each other is finite. -/
theorem finite_of_separated {S : Set ℝ} {m M δ : ℝ} (hS : S ⊆ Icc m M) (hδ : 0 < δ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) : S.Finite := by
  sorry

/-- Lemma `lem:gap-between`: between two points `x < y` of a closed set `C` and a point
`x < z < y` outside `C` there is a gap `(a, b)` of `C` containing `z`, with
`a = sup (C ∩ [x, z])` and `b = inf (C ∩ [z, y])`. -/
theorem exists_gap_between {C : Set ℝ} (hC : IsClosed C) {x y z : ℝ} (hx : x ∈ C) (hy : y ∈ C)
    (hz : z ∉ C) (hxz : x < z) (hzy : z < y) {a b : ℝ} (ha : a = sSup (C ∩ Icc x z))
    (hb : b = sInf (C ∩ Icc z y)) :
    a ∈ C ∧ b ∈ C ∧ x ≤ a ∧ a < z ∧ z < b ∧ b ≤ y ∧ C ∩ Ioo a b = ∅ := by
  sorry

/-- The gap lengths `Λ(C)` of `C ⊆ ℝ` (Definition `def:gap-lengths`): the lengths of the bounded
complementary intervals of `C`. -/
def gapLengths (C : Set ℝ) : Set ℝ :=
  {ℓ | 0 < ℓ ∧ ∃ a ∈ C, a + ℓ ∈ C ∧ C ∩ Ioo a (a + ℓ) = ∅}

/-- The endpoint set `E_δ(K)` (Definition `def:endpoints`): the points `e ∈ K` such that `K` has
no point in `(e, e + δ)` or no point in `(e - δ, e)`. -/
def endpoints (K : Set ℝ) (δ : ℝ) : Set ℝ :=
  {e | e ∈ K ∧ (K ∩ Ioo e (e + δ) = ∅ ∨ K ∩ Ioo (e - δ) e = ∅)}

/-- Definition `def:endpoints`: `E_δ(K) ⊆ E_δ'(K)` if `δ' ≤ δ`. -/
theorem endpoints_subset_of_le {K : Set ℝ} {δ δ' : ℝ} (h : δ' ≤ δ) :
    endpoints K δ ⊆ endpoints K δ' := by
  sorry

/-- Lemma `lem:endpoints-finite`: for bounded `K` and `δ > 0`, `E_δ(K)` is finite. -/
theorem endpoints_finite {K : Set ℝ} (hK : Bornology.IsBounded K) {δ : ℝ} (hδ : 0 < δ) :
    (endpoints K δ).Finite := by
  sorry

/-- Lemma `lem:endpoint-net`: for compact nowhere dense `K` and `ε > 0` there is `δ ∈ (0, 1]`
such that `E_δ(K)` is an `ε`-net of `K`. -/
theorem exists_endpoints_dense {K : Set ℝ} (hK : IsCompact K) (hnd : IsNowhereDense K) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ∃ e ∈ endpoints K δ, |x - e| < ε := by
  sorry

/-- Lemma `lem:dense-member`: if `(A_t)_{t>0}` is increasing and `⋃ A` meets every open
subinterval of `(u, v)`, then for every `ε > 0` some `A_t` is an `ε`-net of `(u, v)`. -/
theorem exists_dense_member {A : ℝ → Set ℝ} (hA : ∀ ⦃t t' : ℝ⦄, 0 < t → t ≤ t' → A t ⊆ A t')
    {u v : ℝ} (huv : u < v)
    (h : ∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo u v → ((⋃ t > 0, A t) ∩ Ioo a b).Nonempty) {ε : ℝ}
    (hε : 0 < ε) : ∃ t > 0, ∀ x ∈ Ioo u v, ∃ a ∈ A t, |x - a| < ε := by
  sorry

end FHW
