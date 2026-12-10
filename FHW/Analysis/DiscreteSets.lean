import FHW.Order.OmegaOrder
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Discrete sets and their ranks

Blueprint chapter `chap:discrete-sets` (`blueprint/src/chapters/discrete-sets.tex`).
-/

namespace FHW

open Set

variable {ι : Type} [Fintype ι]

/-- `IsoIn D x r`: every `y ∈ D` with `‖y - x‖ < r` equals `x` (Definition `def:discrete`). -/
def IsoIn (D : Set (ι → ℝ)) (x : ι → ℝ) (r : ℝ) : Prop :=
  ∀ y ∈ D, ‖y - x‖ < r → y = x

/-- `Iso_D(x, r)` is antitone in `r`. -/
theorem IsoIn.mono {D : Set (ι → ℝ)} {x : ι → ℝ} {r r' : ℝ} (h : IsoIn D x r) (hr : r' ≤ r) :
    IsoIn D x r' :=
  fun y hy hyr ↦ h y hy (hyr.trans_le hr)

/-- `D` is discrete: every point of `D` is isolated in `D` (Definition `def:discrete`). -/
def IsDiscreteSet (D : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ D, ∃ r > 0, IsoIn D x r

/-- Lemma `lem:discrete-iff`: agreement with Mathlib's `IsDiscrete`. -/
theorem isDiscreteSet_iff {D : Set (ι → ℝ)} : IsDiscreteSet D ↔ IsDiscrete D := by
  rw [isDiscrete_iff_nhdsNE]
  refine forall₂_congr fun x _ ↦ ?_
  rw [Filter.inf_principal_eq_bot, Metric.mem_nhdsWithin_iff]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro h y ⟨hy, hyx⟩ hyD
    exact hyx (h y hyD (by rwa [Metric.mem_ball, dist_eq_norm] at hy))
  · intro h y hyD hyr
    by_contra hne
    exact h ⟨by rwa [Metric.mem_ball, dist_eq_norm], hne⟩ hyD

/-- The isolation radius `r(x) = sup {r ∈ (0, 1] | Iso_D(x, r)}` (Definition `def:rank`). -/
noncomputable def isoRadius (D : Set (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  sSup {r | r ∈ Ioc 0 1 ∧ IsoIn D x r}

/-- The rank `ρ(x) = ‖x‖ + 1 / r(x)` (Definition `def:rank`). -/
noncomputable def rankFn (D : Set (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  ‖x‖ + 1 / isoRadius D x

variable {D : Set (ι → ℝ)} {x : ι → ℝ}

/-- The set `I = {r ∈ (0, 1] | Iso_D(x, r)}` is nonempty and bounded above. -/
theorem isoRadius_aux (hD : IsDiscreteSet D) (hx : x ∈ D) :
    ({r | r ∈ Ioc 0 1 ∧ IsoIn D x r} : Set ℝ).Nonempty ∧
      BddAbove ({r | r ∈ Ioc 0 1 ∧ IsoIn D x r} : Set ℝ) := by
  obtain ⟨r₀, hr₀, hiso⟩ := hD x hx
  exact ⟨⟨min r₀ 1, ⟨lt_min hr₀ one_pos, min_le_right _ _⟩, hiso.mono (min_le_left _ _)⟩,
    ⟨1, fun _ hr ↦ hr.1.2⟩⟩

/-- Lemma `lem:isoradius`. -/
theorem le_isoRadius (hD : IsDiscreteSet D) (hx : x ∈ D) {r : ℝ} (hr : r ∈ Ioc 0 1)
    (hrx : IsoIn D x r) : r ≤ isoRadius D x :=
  le_csSup (isoRadius_aux hD hx).2 ⟨hr, hrx⟩

/-- Lemma `lem:isoradius`. -/
theorem isoRadius_pos (hD : IsDiscreteSet D) (hx : x ∈ D) : 0 < isoRadius D x := by
  obtain ⟨r, hr, hrx⟩ := (isoRadius_aux hD hx).1
  exact hr.1.trans_le (le_isoRadius hD hx hr hrx)

/-- Lemma `lem:isoradius`. -/
theorem isoRadius_le_one (hD : IsDiscreteSet D) (hx : x ∈ D) : isoRadius D x ≤ 1 :=
  csSup_le (isoRadius_aux hD hx).1 fun _ hr ↦ hr.1.2

/-- Lemma `lem:isoradius`. -/
theorem iso_isoRadius (hD : IsDiscreteSet D) (hx : x ∈ D) : IsoIn D x (isoRadius D x) := by
  intro y hy hyr
  obtain ⟨r, hr, hyr'⟩ := exists_lt_of_lt_csSup (isoRadius_aux hD hx).1 hyr
  exact hr.2 y hy hyr'

/-- Lemma `lem:rank-finite`: sublevel sets of the rank are finite. -/
theorem finite_rankFn_le (hD : IsDiscreteSet D) (t : ℝ) : {x ∈ D | rankFn D x ≤ t}.Finite := by
  rcases ({x ∈ D | rankFn D x ≤ t} : Set (ι → ℝ)).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h]
    exact finite_empty
  -- for `x ∈ D_t`: `1 ≤ t`, `‖x‖ ≤ t` and `1 / t ≤ r(x)`
  have hbd : ∀ x ∈ {x ∈ D | rankFn D x ≤ t}, 1 ≤ t ∧ ‖x‖ ≤ t ∧ 1 / t ≤ isoRadius D x := by
    rintro x ⟨hx, hxt⟩
    have hr0 := isoRadius_pos hD hx
    have hr1 := isoRadius_le_one hD hx
    have h1 : 1 ≤ 1 / isoRadius D x := by
      rw [le_div_iff₀ hr0]
      linarith
    have hn := norm_nonneg x
    rw [rankFn] at hxt
    have ht1 : 1 ≤ t := by linarith
    refine ⟨ht1, by linarith, ?_⟩
    have h2 : 1 / isoRadius D x ≤ t := by linarith
    rw [div_le_iff₀ hr0] at h2
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < t)]
    linarith
  obtain ⟨ht1, -, -⟩ := hbd x₀ hx₀
  have ht0 : (0 : ℝ) < t := by linarith
  -- `φ(x)_j = ⌊t x_j⌋` is injective on `D_t` with values in a finite box
  refine Set.Finite.of_finite_image (f := fun x j ↦ ⌊t * x j⌋)
    ((Set.Finite.pi fun _ ↦ finite_Icc (-(⌈t * t⌉ + 1)) (⌈t * t⌉ + 1)).subset ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩ j -
    obtain ⟨-, hxt, -⟩ := hbd x hx
    have hxj : |x j| ≤ t := by
      have := (norm_le_pi_norm x j).trans hxt
      rwa [Real.norm_eq_abs] at this
    obtain ⟨hl, hu⟩ := abs_le.1 hxj
    have h1 : t * x j ≤ t * t := mul_le_mul_of_nonneg_left hu ht0.le
    have h2 : t * -t ≤ t * x j := mul_le_mul_of_nonneg_left hl ht0.le
    have hc := Int.le_ceil (t * t)
    have hf1 := Int.floor_le (t * x j)
    have hf2 := Int.sub_one_lt_floor (t * x j)
    refine mem_Icc.2 ⟨?_, ?_⟩
    · have : ((-(⌈t * t⌉ + 1) : ℤ) : ℝ) ≤ (⌊t * x j⌋ : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    · have : (⌊t * x j⌋ : ℝ) ≤ ((⌈t * t⌉ + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
  · intro x hx y hy hxy
    obtain ⟨-, -, hry⟩ := hbd y hy
    have hlt : ‖x - y‖ < isoRadius D y := by
      refine lt_of_lt_of_le ((pi_norm_lt_iff (one_div_pos.2 ht0)).2 fun j ↦ ?_) hry
      have h := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hxy j)
      rw [← mul_sub, abs_mul, abs_of_pos ht0] at h
      rw [Pi.sub_apply, Real.norm_eq_abs, lt_div_iff₀ ht0]
      linarith
    exact iso_isoRadius hD hy.1 x hx.1 hlt

/-- `σ(z) = min {ρ(x) | x ∈ D, f x = z}`, taken as `sInf` (Definition `def:image-order`). -/
noncomputable def imageRank (D : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) (z : ℝ) : ℝ :=
  sInf (rankFn D '' {x ∈ D | f x = z})

/-- The order `≺_f` on `E = f(D)`: lexicographic in `(σ(z), z)`
(Definition `def:image-order`). -/
def imagePrec (D : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) (y z : ℝ) : Prop :=
  y ∈ f '' D ∧ z ∈ f '' D ∧
    (imageRank D f y < imageRank D f z ∨ (imageRank D f y = imageRank D f z ∧ y < z))

/-- Lemma `lem:sigma`: the minimum defining `σ` exists. -/
theorem imageRank_spec (hD : IsDiscreteSet D) {f : (ι → ℝ) → ℝ} {z : ℝ} (hz : z ∈ f '' D) :
    (∃ x ∈ D, f x = z ∧ rankFn D x = imageRank D f z) ∧
      ∀ x' ∈ D, f x' = z → imageRank D f z ≤ rankFn D x' := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hz
  have hFfin : {x ∈ D | f x = z ∧ rankFn D x ≤ rankFn D x₀}.Finite :=
    (finite_rankFn_le hD (rankFn D x₀)).subset fun _ hx ↦ ⟨hx.1, hx.2.2⟩
  obtain ⟨x, hxF, hxmin⟩ := Set.exists_min_image _ (rankFn D) hFfin ⟨x₀, hx₀, hfx₀, le_rfl⟩
  have hle : ∀ x' ∈ D, f x' = z → rankFn D x ≤ rankFn D x' := fun x' hx' hfx' ↦ by
    rcases le_or_gt (rankFn D x') (rankFn D x₀) with h | h
    · exact hxmin x' ⟨hx', hfx', h⟩
    · exact hxF.2.2.trans h.le
  have hσ : imageRank D f z = rankFn D x := by
    refine le_antisymm (csInf_le ⟨rankFn D x, ?_⟩ ⟨x, ⟨hxF.1, hxF.2.1⟩, rfl⟩) ?_
    · rintro _ ⟨x', ⟨hx', hfx'⟩, rfl⟩
      exact hle x' hx' hfx'
    · refine le_csInf ⟨_, x, ⟨hxF.1, hxF.2.1⟩, rfl⟩ ?_
      rintro _ ⟨x', ⟨hx', hfx'⟩, rfl⟩
      exact hle x' hx' hfx'
  refine ⟨⟨x, hxF.1, hxF.2.1, hσ.symm⟩, fun x' hx' hfx' ↦ ?_⟩
  rw [hσ]
  exact hle x' hx' hfx'

/-- Lemma `lem:image-omega`: the image is ω-ordered by `≺_f`. -/
theorem isOmegaOrder_imagePrec (hD : IsDiscreteSet D) {f : (ι → ℝ) → ℝ}
    (hE : (f '' D).Infinite) : IsOmegaOrder (f '' D) (imagePrec D f) := by
  refine isOmegaOrder_of_finite_initSeg hE (fun _ _ h ↦ ⟨h.1, h.2.1⟩) ?_ ?_ ?_ ?_
  · intro y h
    rcases h.2.2 with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
  · intro y z w hyz hzw
    refine ⟨hyz.1, hzw.2.1, ?_⟩
    rcases hyz.2.2 with h1 | ⟨h1, h1'⟩ <;> rcases hzw.2.2 with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (lt_of_lt_of_eq h1 h2)
    · exact Or.inl (lt_of_eq_of_lt h1 h2)
    · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩
  · intro y hy z hz hne
    rcases lt_trichotomy (imageRank D f y) (imageRank D f z) with h | h | h
    · exact Or.inl ⟨hy, hz, Or.inl h⟩
    · rcases hne.lt_or_gt with h' | h'
      · exact Or.inl ⟨hy, hz, Or.inr ⟨h, h'⟩⟩
      · exact Or.inr ⟨hz, hy, Or.inr ⟨h.symm, h'⟩⟩
    · exact Or.inr ⟨hz, hy, Or.inl h⟩
  · -- `{y | y ≺_f z} ⊆ f(D_{σ(z)})`
    intro z _
    refine ((finite_rankFn_le hD (imageRank D f z)).image f).subset fun y hy ↦ ?_
    obtain ⟨x, hx, hfx, hρ⟩ := (imageRank_spec hD hy.1).1
    refine ⟨x, ⟨hx, ?_⟩, hfx⟩
    rw [hρ]
    rcases hy.2.2 with h | ⟨h, -⟩
    · exact h.le
    · exact h.le

end FHW
