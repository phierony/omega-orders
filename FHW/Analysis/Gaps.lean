import Mathlib.Analysis.Normed.Order.Lattice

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
  have hinj : InjOn (fun x : ℝ ↦ ⌊(x - m) / δ⌋₊) S := by
    intro x hx y hy hxy
    have hxy' : ⌊(x - m) / δ⌋₊ = ⌊(y - m) / δ⌋₊ := hxy
    by_contra hne
    have h1 := Nat.floor_le (div_nonneg (sub_nonneg.2 (hS hx).1) hδ.le)
    have h2 := Nat.lt_floor_add_one ((x - m) / δ)
    have h3 := Nat.floor_le (div_nonneg (sub_nonneg.2 (hS hy).1) hδ.le)
    have h4 := Nat.lt_floor_add_one ((y - m) / δ)
    rw [hxy'] at h1 h2
    have e1 : (x - y) / δ < 1 := by
      rw [show (x - y) / δ = (x - m) / δ - (y - m) / δ by ring]
      linarith
    have e2 : (y - x) / δ < 1 := by
      rw [show (y - x) / δ = (y - m) / δ - (x - m) / δ by ring]
      linarith
    have hlt : |x - y| < δ := abs_sub_lt_iff.2 ⟨(div_lt_one hδ).1 e1, (div_lt_one hδ).1 e2⟩
    exact absurd (h x hx y hy hne) (not_le.2 hlt)
  refine Set.Finite.of_finite_image ((Set.finite_Iic ⌊(M - m) / δ⌋₊).subset ?_) hinj
  rintro _ ⟨x, hx, rfl⟩
  exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(hS hx).2]) hδ.le)

/-- Lemma `lem:gap-between`: between two points `x < y` of a closed set `C` and a point
`x < z < y` outside `C` there is a gap `(a, b)` of `C` containing `z`, with
`a = sup (C ∩ [x, z])` and `b = inf (C ∩ [z, y])`. -/
theorem exists_gap_between {C : Set ℝ} (hC : IsClosed C) {x y z : ℝ} (hx : x ∈ C) (hy : y ∈ C)
    (hz : z ∉ C) (hxz : x < z) (hzy : z < y) {a b : ℝ} (ha : a = sSup (C ∩ Icc x z))
    (hb : b = sInf (C ∩ Icc z y)) :
    a ∈ C ∧ b ∈ C ∧ x ≤ a ∧ a < z ∧ z < b ∧ b ≤ y ∧ C ∩ Ioo a b = ∅ := by
  subst ha hb
  have ha := (isCompact_Icc.inter_left hC : IsCompact (C ∩ Icc x z)).sSup_mem
    ⟨x, hx, le_rfl, hxz.le⟩
  have hb := (isCompact_Icc.inter_left hC : IsCompact (C ∩ Icc z y)).sInf_mem
    ⟨y, hy, hzy.le, le_rfl⟩
  have haz : sSup (C ∩ Icc x z) < z := lt_of_le_of_ne ha.2.2 fun h ↦ hz (h ▸ ha.1)
  have hzb : z < sInf (C ∩ Icc z y) := lt_of_le_of_ne hb.2.1 fun h ↦ hz (h ▸ hb.1)
  refine ⟨ha.1, hb.1, ha.2.1, haz, hzb, hb.2.2, ?_⟩
  refine eq_empty_iff_forall_notMem.2 fun c ⟨hc, hac, hcb⟩ ↦ ?_
  rcases lt_trichotomy c z with hcz | rfl | hcz
  · exact not_le.2 hac (le_csSup ⟨z, fun _ h ↦ h.2.2⟩ ⟨hc, ha.2.1.trans hac.le, hcz.le⟩)
  · exact hz hc
  · exact not_le.2 hcb (csInf_le ⟨z, fun _ h ↦ h.2.1⟩ ⟨hc, hcz.le, hcb.le.trans hb.2.2⟩)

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
  rintro e ⟨heK, h1 | h2⟩
  · refine ⟨heK, Or.inl (subset_empty_iff.1 ?_)⟩
    rw [← h1]
    exact inter_subset_inter_right K (Ioo_subset_Ioo_right (by linarith))
  · refine ⟨heK, Or.inr (subset_empty_iff.1 ?_)⟩
    rw [← h2]
    exact inter_subset_inter_right K (Ioo_subset_Ioo_left (by linarith))

/-- Lemma `lem:endpoints-finite`: for bounded `K` and `δ > 0`, `E_δ(K)` is finite. -/
theorem endpoints_finite {K : Set ℝ} (hK : Bornology.IsBounded K) {δ : ℝ} (hδ : 0 < δ) :
    (endpoints K δ).Finite := by
  have hKI := hK.subset_Icc_sInf_sSup
  -- right endpoints are `δ`-separated
  have hR : {e | e ∈ K ∧ K ∩ Ioo e (e + δ) = ∅}.Finite := by
    have key : ∀ {x y : ℝ}, x ∈ K ∧ K ∩ Ioo x (x + δ) = ∅ → y ∈ K → x < y → x + δ ≤ y := by
      intro x y hx hy hxy
      by_contra hc
      have hmem : y ∈ K ∩ Ioo x (x + δ) := ⟨hy, hxy, not_le.1 hc⟩
      rw [hx.2] at hmem
      exact hmem
    refine finite_of_separated (fun e he ↦ hKI he.1) hδ fun x hx y hy hxy ↦ ?_
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact le_abs.2 (Or.inr (by linarith [key hx hy.1 hlt]))
    · exact le_abs.2 (Or.inl (by linarith [key hy hx.1 hlt]))
  -- left endpoints are `δ`-separated
  have hL : {e | e ∈ K ∧ K ∩ Ioo (e - δ) e = ∅}.Finite := by
    have key : ∀ {x y : ℝ}, y ∈ K ∧ K ∩ Ioo (y - δ) y = ∅ → x ∈ K → x < y → x ≤ y - δ := by
      intro x y hy hx hxy
      by_contra hc
      have hmem : x ∈ K ∩ Ioo (y - δ) y := ⟨hx, not_le.1 hc, hxy⟩
      rw [hy.2] at hmem
      exact hmem
    refine finite_of_separated (fun e he ↦ hKI he.1) hδ fun x hx y hy hxy ↦ ?_
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact le_abs.2 (Or.inr (by linarith [key hy hx.1 hlt]))
    · exact le_abs.2 (Or.inl (by linarith [key hx hy.1 hlt]))
  refine (hR.union hL).subset ?_
  rintro e ⟨he, h1 | h2⟩
  · exact Or.inl ⟨he, h1⟩
  · exact Or.inr ⟨he, h2⟩

/-- Lemma `lem:endpoint-net`: for compact nowhere dense `K` and `ε > 0` there is `δ ∈ (0, 1]`
such that `E_δ(K)` is an `ε`-net of `K`. -/
theorem exists_endpoints_dense {K : Set ℝ} (hK : IsCompact K) (hnd : IsNowhereDense K) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ∃ e ∈ endpoints K δ, |x - e| < ε := by
  have hKc : IsClosed K := hK.isClosed
  have hint : interior K = ∅ := by
    have h : interior (closure K) = ∅ := hnd
    rwa [hKc.closure_eq] at h
  -- each point of `K` is within `ε / 2` of an endpoint of a gap of `K`
  have step : ∀ x ∈ K, ∃ d > 0, ∃ e ∈ endpoints K d, |x - e| < ε / 2 := by
    intro x hx
    obtain ⟨z, hz, hzK⟩ : ∃ z ∈ Ioo (x - ε / 2) (x + ε / 2), z ∉ K := by
      refine not_subset.1 fun hcon ↦ ?_
      have hsub : Ioo (x - ε / 2) (x + ε / 2) ⊆ interior K := interior_maximal hcon isOpen_Ioo
      rw [hint] at hsub
      exact hsub (show x ∈ Ioo (x - ε / 2) (x + ε / 2) from ⟨by linarith, by linarith⟩)
    rcases lt_or_gt_of_ne (fun h : z = x ↦ hzK (h ▸ hx)) with hzx | hxz
    · -- `z < x`: the least point `b` of `K ∩ [z, x]`
      have hb := (isCompact_Icc.inter_left hKc : IsCompact (K ∩ Icc z x)).sInf_mem
        ⟨x, hx, hzx.le, le_rfl⟩
      have hzb : z < sInf (K ∩ Icc z x) := lt_of_le_of_ne hb.2.1 fun h ↦ hzK (h ▸ hb.1)
      refine ⟨sInf (K ∩ Icc z x) - z, by linarith, sInf (K ∩ Icc z x), ⟨hb.1, Or.inr ?_⟩, ?_⟩
      · rw [show sInf (K ∩ Icc z x) - (sInf (K ∩ Icc z x) - z) = z by ring]
        refine eq_empty_iff_forall_notMem.2 fun c ⟨hcK, hzc, hcb⟩ ↦ ?_
        exact not_le.2 hcb
          (csInf_le ⟨z, fun _ h ↦ h.2.1⟩ ⟨hcK, hzc.le, hcb.le.trans hb.2.2⟩)
      · rw [abs_of_nonneg (by linarith [hb.2.2])]
        linarith [hz.1]
    · -- `x < z`: the greatest point `a` of `K ∩ [x, z]`
      have ha := (isCompact_Icc.inter_left hKc : IsCompact (K ∩ Icc x z)).sSup_mem
        ⟨x, hx, le_rfl, hxz.le⟩
      have haz : sSup (K ∩ Icc x z) < z := lt_of_le_of_ne ha.2.2 fun h ↦ hzK (h ▸ ha.1)
      refine ⟨z - sSup (K ∩ Icc x z), by linarith, sSup (K ∩ Icc x z), ⟨ha.1, Or.inl ?_⟩, ?_⟩
      · rw [show sSup (K ∩ Icc x z) + (z - sSup (K ∩ Icc x z)) = z by ring]
        refine eq_empty_iff_forall_notMem.2 fun c ⟨hcK, hac, hcz⟩ ↦ ?_
        exact not_le.2 hac
          (le_csSup ⟨z, fun _ h ↦ h.2.2⟩ ⟨hcK, ha.2.1.trans hac.le, hcz.le⟩)
      · rw [abs_of_nonpos (by linarith [ha.2.1])]
        linarith [hz.2]
  choose d hd e he hxe using fun x : K ↦ step x x.2
  -- finitely many of the intervals `(x - ε / 2, x + ε / 2)` cover `K`
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ Ioo ((x : ℝ) - ε / 2) (x + ε / 2))
    (fun _ ↦ isOpen_Ioo) fun x hx ↦
      mem_iUnion.2 ⟨⟨x, hx⟩, show x ∈ Ioo (x - ε / 2) (x + ε / 2) from ⟨by linarith, by linarith⟩⟩
  by_cases htne : t.Nonempty
  · have hδ₀ : 0 < t.inf' htne d := (Finset.lt_inf'_iff htne).2 fun i _ ↦ hd i
    refine ⟨min 1 (t.inf' htne d), ⟨lt_min one_pos hδ₀, min_le_left _ _⟩, fun y hy ↦ ?_⟩
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
    refine ⟨e i, endpoints_subset_of_le ((min_le_right _ _).trans (Finset.inf'_le (f := d) hi))
      (he i), ?_⟩
    obtain ⟨h1, h2⟩ := abs_sub_lt_iff.1 (hxe i)
    exact abs_sub_lt_iff.2 ⟨by linarith [hyi.2], by linarith [hyi.1]⟩
  · refine ⟨1, ⟨one_pos, le_rfl⟩, fun y hy ↦ ?_⟩
    have hy' := ht hy
    rw [Finset.not_nonempty_iff_eq_empty.1 htne] at hy'
    simp at hy'

/-- Lemma `lem:dense-member`: if `(A_t)_{t>0}` is increasing and `⋃ A` meets every open
subinterval of `(u, v)`, then for every `ε > 0` some `A_t` is an `ε`-net of `(u, v)`. -/
theorem exists_dense_member {A : ℝ → Set ℝ} (hA : ∀ ⦃t t' : ℝ⦄, 0 < t → t ≤ t' → A t ⊆ A t')
    {u v : ℝ} (huv : u < v)
    (h : ∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo u v → ((⋃ t > 0, A t) ∩ Ioo a b).Nonempty) {ε : ℝ}
    (hε : 0 < ε) : ∃ t > 0, ∀ x ∈ Ioo u v, ∃ a ∈ A t, |x - a| < ε := by
  -- a grid of `N` intervals of length `w = (v - u) / N < ε`
  obtain ⟨N, hN⟩ := exists_nat_gt ((v - u) / ε)
  have hvu : 0 < v - u := sub_pos.2 huv
  have hNpos : (0 : ℝ) < N := lt_trans (div_pos hvu hε) hN
  have hw0 : 0 < (v - u) / N := div_pos hvu hNpos
  have hNw : (N : ℝ) * ((v - u) / N) = v - u := by field_simp [hNpos.ne']
  have hwε : (v - u) / N < ε := by
    rw [div_lt_iff₀ hε] at hN
    rw [div_lt_iff₀ hNpos]
    linarith
  set w := (v - u) / N
  -- each grid interval contains a point of some `A t`
  have hgrid : ∀ k < N, ∃ t > 0, ∃ a ∈ A t, a ∈ Ioo (u + k * w) (u + (k + 1) * w) := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
    have hkw : 0 ≤ (k : ℝ) * w := mul_nonneg (Nat.cast_nonneg k) hw0.le
    have hk1w : ((k : ℝ) + 1) * w ≤ N * w := mul_le_mul_of_nonneg_right hk' hw0.le
    obtain ⟨a, ha, hak⟩ := h (u + k * w) (u + (k + 1) * w) (by linarith)
      (Ioo_subset_Ioo (by linarith) (by linarith))
    obtain ⟨t, ht, hat⟩ := mem_iUnion₂.1 ha
    exact ⟨t, ht, a, hat, hak⟩
  choose! tk htk ak hak hakI using hgrid
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, tk k :=
    Finset.sum_nonneg fun k hk ↦ (htk k (Finset.mem_range.1 hk)).le
  refine ⟨∑ k ∈ Finset.range N, tk k + 1, by linarith, fun x hx ↦ ?_⟩
  -- `x` lies in the grid interval number `k = ⌊(x - u) / w⌋`
  have hxu : 0 ≤ (x - u) / w := div_nonneg (sub_nonneg.2 hx.1.le) hw0.le
  set k := ⌊(x - u) / w⌋₊
  have hk : k < N := (Nat.floor_lt hxu).2 ((div_lt_iff₀ hw0).2 (by linarith [hx.2]))
  have h1 : (k : ℝ) * w ≤ x - u := (le_div_iff₀ hw0).1 (Nat.floor_le hxu)
  have h2 : x - u < ((k : ℝ) + 1) * w := (div_lt_iff₀ hw0).1 (Nat.lt_floor_add_one _)
  have hle : tk k ≤ ∑ k ∈ Finset.range N, tk k :=
    Finset.single_le_sum (fun j hj ↦ (htk j (Finset.mem_range.1 hj)).le) (Finset.mem_range.2 hk)
  refine ⟨ak k, hA (htk k hk) (by linarith) (hak k hk), ?_⟩
  have h3 := hakI k hk
  exact abs_sub_lt_iff.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩

end FHW
