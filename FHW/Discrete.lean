import Mathlib
import FHW.Field

/-!
# Discrete sets with a somewhere dense image (Chapter 11, Section 11.6)

Throughout, `ι` is a finite type and `‖x‖ = max_j |x j|` is the sup norm on `ℝ^ι`.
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

/-! ### Definability of the image and its order -/

/-- `m = ‖y‖` in terms of the coordinates of `y`. -/
theorem eq_norm_iff_coord (y : ι → ℝ) (m : ℝ) : m = ‖y‖ ↔
    0 ≤ m ∧ (∀ j, y j ≤ m ∧ -y j ≤ m) ∧ (m = 0 ∨ ∃ j, y j = m ∨ -y j = m) := by
  have hcoord : ∀ j, |y j| ≤ ‖y‖ := fun j ↦ by
    have := norm_le_pi_norm y j
    rwa [Real.norm_eq_abs] at this
  constructor
  · rintro rfl
    refine ⟨norm_nonneg y, fun j ↦ ⟨(le_abs_self _).trans (hcoord j),
      (neg_le_abs _).trans (hcoord j)⟩, ?_⟩
    rcases isEmpty_or_nonempty ι with hι | hι
    · left
      rw [Subsingleton.elim y 0, norm_zero]
    · right
      obtain ⟨j, hj⟩ := Finite.exists_max fun j ↦ |y j|
      have hyj : ‖y‖ = |y j| := le_antisymm
        ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ by
          rw [Real.norm_eq_abs]
          exact hj i) (hcoord j)
      refine ⟨j, ?_⟩
      rcases abs_choice (y j) with h | h
      · left
        rw [hyj, h]
      · right
        rw [hyj, h]
  · rintro ⟨hm0, hle, hatt⟩
    refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg hm0).2 fun j ↦ ?_)
    · rcases hatt with rfl | ⟨j, h | h⟩
      · exact norm_nonneg y
      · rw [← h]
        exact (le_abs_self _).trans (hcoord j)
      · rw [← h]
        exact (neg_le_abs _).trans (hcoord j)
    · rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [(hle j).2], (hle j).1⟩

/-- `‖y - x‖ < r` in terms of the coordinates. -/
theorem norm_sub_lt_iff_coord (x y : ι → ℝ) (r : ℝ) :
    ‖y - x‖ < r ↔ 0 < r ∧ ∀ j, x j - r < y j ∧ y j < x j + r := by
  constructor
  · intro h
    refine ⟨(norm_nonneg _).trans_lt h, fun j ↦ ?_⟩
    have h1 := (norm_le_pi_norm (y - x) j).trans_lt h
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    obtain ⟨h2, h3⟩ := abs_sub_lt_iff.1 h1
    constructor <;> linarith
  · rintro ⟨hr, h⟩
    refine (pi_norm_lt_iff hr).2 fun j ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact abs_sub_lt_iff.2 ⟨by linarith [(h j).2], by linarith [(h j).1]⟩

open DefStructure MvPolynomial in
/-- Item 1 of Lemma `lem:image-def`: `m = ‖x‖` is definable. -/
theorem defPred_eq_norm {S : DefStructure} (hS : S.ExpandsField) {α : Type} [Finite α]
    (xs : ι → α) (m : α) : S.DefPred fun w : α → ℝ ↦ w m = ‖w ∘ xs‖ := by
  have h := (DefPred.poly_le hS 0 (X m)).and
    ((DefPred.forall_finite fun j ↦ (DefPred.poly_le hS (X (xs j)) (X m)).and
      (DefPred.poly_le hS (-X (xs j)) (X m))).and
    ((DefPred.poly_eq hS (X m) 0).or (DefPred.exists_finite fun j ↦
      (DefPred.poly_eq hS (X (xs j)) (X m)).or (DefPred.poly_eq hS (-X (xs j)) (X m)))))
  refine h.of_iff fun w ↦ ?_
  simp only [map_zero, map_neg, eval_X]
  exact (eq_norm_iff_coord (w ∘ xs) (w m)).symm

open DefStructure MvPolynomial in
/-- Item 2 of Lemma `lem:image-def`: `‖y - x‖ < r` is definable. -/
theorem defPred_norm_sub_lt {S : DefStructure} (hS : S.ExpandsField) {α : Type} [Finite α]
    (xs ys : ι → α) (r : α) : S.DefPred fun w : α → ℝ ↦ ‖w ∘ ys - w ∘ xs‖ < w r := by
  have h := (DefPred.poly_lt hS 0 (X r)).and (DefPred.forall_finite fun j ↦
    (DefPred.poly_lt hS (X (xs j) - X r) (X (ys j))).and
      (DefPred.poly_lt hS (X (ys j)) (X (xs j) + X r)))
  refine h.of_iff fun w ↦ ?_
  simp only [map_zero, map_sub, map_add, eval_X]
  exact (norm_sub_lt_iff_coord (w ∘ xs) (w ∘ ys) (w r)).symm

open DefStructure in
/-- Item 3 of Lemma `lem:image-def`: `Iso_D(x, r)` is definable. -/
theorem defPred_isoIn {S : DefStructure} (hS : S.ExpandsField) (hD_def : S.Def D) {α : Type}
    [Finite α] (xs : ι → α) (r : α) : S.DefPred fun w : α → ℝ ↦ IsoIn D (w ∘ xs) (w r) := by
  have hD' : S.DefPred fun y : ι → ℝ ↦ y ∈ D := hD_def
  have hDy : S.DefPred fun v : α ⊕ ι → ℝ ↦ v ∘ Sum.inr ∈ D := hD'.reindex Sum.inr
  have h := DefPred.forall_sum ((hDy.and (defPred_norm_sub_lt hS (Sum.inl ∘ xs) Sum.inr
    (Sum.inl r))).imp (DefPred.forall_finite fun j ↦ DefPred.eq (Sum.inr j) (Sum.inl (xs j))))
  refine h.of_iff fun w ↦ ?_
  change (∀ y : ι → ℝ, (y ∈ D ∧ ‖y - w ∘ xs‖ < w r) → ∀ j, y j = w (xs j)) ↔ _
  exact ⟨fun h y hy hyr ↦ funext (h y ⟨hy, hyr⟩), fun h y hy j ↦ congrFun (h y hy.1 hy.2) j⟩

/-- Item 4 of Lemma `lem:image-def`: `r(x)` is the largest `r ∈ (0, 1]` with `Iso_D(x, r)`. -/
theorem eq_isoRadius_iff (hD : IsDiscreteSet D) (hx : x ∈ D) (s : ℝ) :
    s = isoRadius D x ↔ s ∈ Ioc 0 1 ∧ IsoIn D x s ∧ ∀ r ∈ Ioc 0 1, IsoIn D x r → r ≤ s := by
  constructor
  · rintro rfl
    exact ⟨⟨isoRadius_pos hD hx, isoRadius_le_one hD hx⟩, iso_isoRadius hD hx,
      fun r hr hrx ↦ le_isoRadius hD hx hr hrx⟩
  · rintro ⟨hs, hsx, hmax⟩
    exact le_antisymm (le_isoRadius hD hx hs hsx)
      (hmax _ ⟨isoRadius_pos hD hx, isoRadius_le_one hD hx⟩ (iso_isoRadius hD hx))

open DefStructure MvPolynomial in
/-- Item 4 of Lemma `lem:image-def`: `x ∈ D ∧ s = r(x)` is definable. -/
theorem defPred_isoRadius {S : DefStructure} (hS : S.ExpandsField) (hD : IsDiscreteSet D)
    (hD_def : S.Def D) {α : Type} [Finite α] (xs : ι → α) (s : α) :
    S.DefPred fun w : α → ℝ ↦ w ∘ xs ∈ D ∧ w s = isoRadius D (w ∘ xs) := by
  have hI : ∀ {β : Type} [Finite β] (i : β), S.DefPred fun w : β → ℝ ↦ w i ∈ Ioc 0 1 :=
    fun i ↦ ((DefPred.poly_lt hS 0 (X i)).and (DefPred.poly_le hS (X i) 1)).of_iff fun w ↦ by
      simp only [map_zero, map_one, eval_X]
      exact Iff.rfl
  have hD' : S.DefPred fun y : ι → ℝ ↦ y ∈ D := hD_def
  have hDx : S.DefPred fun w : α → ℝ ↦ w ∘ xs ∈ D := hD'.reindex xs
  have h := hDx.and ((hI s).and ((defPred_isoIn hS hD_def xs s).and (DefPred.forall_option
    ((hI (none : Option α)).imp ((defPred_isoIn hS hD_def (some ∘ xs) none).imp
      (DefPred.le none (some s)))))))
  refine h.of_iff fun w ↦ and_congr_right fun hx ↦ ?_
  exact (eq_isoRadius_iff hD hx (w s)).symm

/-- Item 5 of Lemma `lem:image-def`: the rank via `m = ‖x‖` and `r = r(x)`. -/
theorem eq_rankFn_iff (hD : IsDiscreteSet D) (x : ι → ℝ) (s : ℝ) :
    (x ∈ D ∧ s = rankFn D x) ↔
      ∃ m r : ℝ, m = ‖x‖ ∧ (x ∈ D ∧ r = isoRadius D x) ∧ (s - m) * r = 1 := by
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨‖x‖, isoRadius D x, rfl, ⟨hx, rfl⟩, ?_⟩
    rw [rankFn, add_sub_cancel_left, one_div_mul_cancel (isoRadius_pos hD hx).ne']
  · rintro ⟨m, r, rfl, ⟨hx, rfl⟩, h⟩
    refine ⟨hx, ?_⟩
    rw [rankFn, ← eq_one_div_of_mul_eq_one_left h]
    ring

open DefStructure MvPolynomial in
/-- Item 5 of Lemma `lem:image-def`: `x ∈ D ∧ s = ρ(x)` is definable. -/
theorem defPred_rankFn {S : DefStructure} (hS : S.ExpandsField) (hD : IsDiscreteSet D)
    (hD_def : S.Def D) {α : Type} [Finite α] (xs : ι → α) (s : α) :
    S.DefPred fun w : α → ℝ ↦ w ∘ xs ∈ D ∧ w s = rankFn D (w ∘ xs) := by
  -- the bound `m` is `some none` and the bound `r` is `none`
  have h := DefPred.exists_option (DefPred.exists_option
    ((defPred_eq_norm hS (some ∘ some ∘ xs) (some none)).and
      ((defPred_isoRadius hS hD hD_def (some ∘ some ∘ xs) none).and
        (DefPred.poly_eq hS ((X (some (some s)) - X (some none)) * X none) 1))))
  refine h.of_iff fun w ↦ ?_
  simp only [map_mul, map_sub, map_one, eval_X]
  exact (eq_rankFn_iff hD (w ∘ xs) (w s)).symm

/-- Item 7 of Lemma `lem:image-def`: `σ(z)` is the least rank of a preimage of `z`. -/
theorem eq_imageRank_iff (hD : IsDiscreteSet D) {f : (ι → ℝ) → ℝ} {z : ℝ} (hz : z ∈ f '' D)
    (s : ℝ) : s = imageRank D f z ↔
      (∃ x : ι → ℝ, (x ∈ D ∧ z = f x) ∧ (x ∈ D ∧ s = rankFn D x)) ∧
        ∀ x : ι → ℝ, (x ∈ D ∧ z = f x) → ∃ s', (x ∈ D ∧ s' = rankFn D x) ∧ s ≤ s' := by
  obtain ⟨⟨x₀, hx₀, hfx₀, hρ₀⟩, hmin⟩ := imageRank_spec hD hz
  constructor
  · rintro rfl
    exact ⟨⟨x₀, ⟨hx₀, hfx₀.symm⟩, hx₀, hρ₀.symm⟩,
      fun x hx ↦ ⟨_, ⟨hx.1, rfl⟩, hmin x hx.1 hx.2.symm⟩⟩
  · rintro ⟨⟨x, ⟨hxD, hzx⟩, -, rfl⟩, h⟩
    obtain ⟨s', ⟨-, rfl⟩, hs'⟩ := h x₀ ⟨hx₀, hfx₀.symm⟩
    exact le_antisymm (hs'.trans hρ₀.le) (hmin x hxD hzx.symm)

omit [Fintype ι] in
/-- Lemma `lem:image-def`: the image `E = f(D)` is definable. Here
`Γ_f = {x : Option ι → ℝ | x ∘ some ∈ D ∧ x none = f (x ∘ some)}`. -/
theorem def_image [Finite ι] {S : DefStructure} {f : (ι → ℝ) → ℝ}
    (hf : S.Def {x : Option ι → ℝ | x ∘ some ∈ D ∧ x none = f (x ∘ some)}) :
    S.Def {x : Fin 1 → ℝ | x 0 ∈ f '' D} := by
  have hΓ : S.DefPred fun x : Option ι → ℝ ↦ x ∘ some ∈ D ∧ x none = f (x ∘ some) := hf
  have h := DefStructure.DefPred.exists_sum
    (hΓ.reindex (Option.elim' (Sum.inl 0) Sum.inr : Option ι → Fin 1 ⊕ ι))
  change S.DefPred fun x : Fin 1 → ℝ ↦ x 0 ∈ f '' D
  refine h.of_iff fun x ↦ ?_
  change (∃ y : ι → ℝ, y ∈ D ∧ x 0 = f y) ↔ x 0 ∈ f '' D
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h.symm⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h.symm⟩⟩

open DefStructure in
/-- Item 7 of Lemma `lem:image-def`: `z ∈ E ∧ s = σ(z)` is definable. -/
theorem defPred_imageRank {S : DefStructure} (hS : S.ExpandsField) (hD : IsDiscreteSet D)
    (hD_def : S.Def D) {f : (ι → ℝ) → ℝ}
    (hf : S.Def {x : Option ι → ℝ | x ∘ some ∈ D ∧ x none = f (x ∘ some)})
    {α : Type} [Finite α] (z s : α) :
    S.DefPred fun w : α → ℝ ↦ w z ∈ f '' D ∧ w s = imageRank D f (w z) := by
  have hE := DefPred.mem (def_image hf) z
  have hΓ : S.DefPred fun x : Option ι → ℝ ↦ x ∘ some ∈ D ∧ x none = f (x ∘ some) := hf
  -- `Γ(x, z)` over `α ⊕ ι`, with `x = inr`
  have hΓ' := hΓ.reindex (Option.elim' (Sum.inl z) Sum.inr : Option ι → α ⊕ ι)
  have h1 := DefPred.exists_sum (hΓ'.and (defPred_rankFn hS hD hD_def Sum.inr (Sum.inl s)))
  have h2 := DefPred.forall_sum (hΓ'.imp (DefPred.exists_option
    ((defPred_rankFn hS hD hD_def (some ∘ Sum.inr : ι → Option (α ⊕ ι)) none).and
      (DefPred.le (some (Sum.inl s)) none))))
  refine (hE.and (h1.and h2)).of_iff fun w ↦ and_congr_right fun hz ↦ ?_
  exact (eq_imageRank_iff hD hz (w s)).symm

/-- Lemma `lem:image-def`: the order `≺_f` is definable. -/
theorem def_imagePrec {S : DefStructure} (hS : S.ExpandsField) (hD : IsDiscreteSet D)
    (hD_def : S.Def D) {f : (ι → ℝ) → ℝ}
    (hf : S.Def {x : Option ι → ℝ | x ∘ some ∈ D ∧ x none = f (x ∘ some)}) :
    S.Def {x : Fin 2 → ℝ | imagePrec D f (x 0) (x 1)} := by
  have hE := def_image hf
  -- the bound `s = σ(y)` is `some none` and the bound `s' = σ(z)` is `none`
  have h := (DefStructure.DefPred.mem hE (0 : Fin 2)).and ((DefStructure.DefPred.mem hE 1).and
    (DefStructure.DefPred.exists_option (DefStructure.DefPred.exists_option
      ((defPred_imageRank hS hD hD_def hf (some (some 0)) (some none)).and
        ((defPred_imageRank hS hD hD_def hf (some (some 1)) none).and
          ((DefStructure.DefPred.lt (some none) none).or
            ((DefStructure.DefPred.eq (some none) none).and
              (DefStructure.DefPred.lt (some (some 0)) (some (some 1))))))))))
  change S.DefPred fun x : Fin 2 → ℝ ↦ imagePrec D f (x 0) (x 1)
  refine h.of_iff fun x ↦ and_congr_right fun hy ↦ and_congr_right fun hz ↦ ?_
  change (∃ s s' : ℝ, (x 0 ∈ f '' D ∧ s = imageRank D f (x 0)) ∧
    (x 1 ∈ f '' D ∧ s' = imageRank D f (x 1)) ∧ (s < s' ∨ (s = s' ∧ x 0 < x 1))) ↔ _
  constructor
  · rintro ⟨s, s', ⟨-, rfl⟩, ⟨-, rfl⟩, h⟩
    exact h
  · intro h
    exact ⟨_, _, ⟨hy, rfl⟩, ⟨hz, rfl⟩, h⟩

/-- Lemma `lem:somewhere-dense`. -/
theorem exists_dense_Ioo_of_interior_closure {E : Set ℝ} (hE : (interior (closure E)).Nonempty) :
    ∃ u v : ℝ, u < v ∧ (∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo u v → (E ∩ Ioo a b).Nonempty) ∧
      E.Infinite := by
  obtain ⟨u, v, huv, hsub⟩ := exists_Ioo_subset_of_interior_nonempty hE
  refine ⟨u, v, huv, fun a b hab hab' ↦ ?_, fun hfin ↦ ?_⟩
  · have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    exact (closure_inter_open_nonempty_iff isOpen_Ioo).1 ⟨_, hsub (hab' hmid), hmid⟩
  · rw [hfin.isClosed.closure_eq] at hsub
    exact (Set.Ioo_infinite huv) (hfin.subset hsub)

/-- Theorem `thm:discrete-Z`: a definable discrete `D ⊆ ℝ^ι` with a definable `f` whose image
is somewhere dense yields `ℤ` and every open subset of every `ℝ^κ`, `κ` finite. -/
theorem DefStructure.def_int_of_discrete {S : DefStructure} (hS : S.ExpandsField)
    (hD : IsDiscreteSet D) (hD_def : S.Def D) {f : (ι → ℝ) → ℝ}
    (hf : S.Def {x : Option ι → ℝ | x ∘ some ∈ D ∧ x none = f (x ∘ some)})
    (hE : (interior (closure (f '' D))).Nonempty) :
    S.Def {x : Fin 1 → ℝ | x 0 ∈ range ((↑) : ℤ → ℝ)} ∧
      ∀ (κ : Type) [Finite κ] (W : Set (κ → ℝ)), IsOpen W → S.Def W := by
  obtain ⟨u, v, huv, hdense, hinf⟩ := exists_dense_Ioo_of_interior_closure hE
  have hDO : S.IsDenseOmegaOrderable (f '' D) :=
    ⟨def_image hf, ⟨u, v, huv, hdense⟩,
      ⟨imagePrec D f, isOmegaOrder_imagePrec hD hinf, def_imagePrec hS hD hD_def hf⟩⟩
  exact ⟨DefStructure.def_int hS hDO, fun _ _ _ hW ↦ DefStructure.def_isOpen hS hDO hW⟩

omit [Fintype ι] in
/-- Corollary `cor:discrete-fo`: first-order form. `D ⊆ ℝ^ι` is discrete in Mathlib's sense. -/
theorem def_int_of_discrete_firstOrder [Finite ι] {L : FirstOrder.Language} [L.Structure ℝ]
    (hlt : (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1})
    (hadd : (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 2 = x 0 + x 1})
    (hmul : (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 2 = x 0 * x 1})
    (hD : IsDiscrete D) (hD_def : (univ : Set ℝ).Definable L D) {f : (ι → ℝ) → ℝ}
    (hf : (univ : Set ℝ).Definable L {x : Option ι → ℝ | x ∘ some ∈ D ∧ x none = f (x ∘ some)})
    (hE : (interior (closure (f '' D))).Nonempty) :
    (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ range ((↑) : ℤ → ℝ)} ∧
      ∀ (κ : Type) [Finite κ] (W : Set (κ → ℝ)), IsOpen W → (univ : Set ℝ).Definable L W := by
  have : Fintype ι := Fintype.ofFinite ι
  exact DefStructure.def_int_of_discrete (S := DefStructure.ofLanguage L hlt) ⟨hadd, hmul⟩
    (isDiscreteSet_iff.2 hD) hD_def hf hE

end FHW
