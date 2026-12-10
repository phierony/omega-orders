import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Squeezing ℝ into an interval

Blueprint chapter `chap:squeeze` (`blueprint/src/chapters/field-squeeze.tex`).
-/

namespace FHW

open Set

/-! ### Squeezing `ℝ` into an interval -/

/-- `θ(y) = (1 + y / (1 + |y|)) / 2` (Definition `def:theta`). -/
noncomputable def theta (y : ℝ) : ℝ :=
  (1 + y / (1 + |y|)) / 2

/-- The squeeze map `h_{a,b}(y) = a + (b - a) θ(y)` (Definition `def:theta`). -/
noncomputable def squeeze (a b y : ℝ) : ℝ :=
  a + (b - a) * theta y

/-- Lemma `lem:theta` (1), `y ≥ 0`. -/
theorem theta_of_nonneg {y : ℝ} (hy : 0 ≤ y) : theta y = 1 - 1 / (2 * (1 + y)) := by
  have h1 : (1 + y) ≠ 0 := (by linarith : (0 : ℝ) < 1 + y).ne'
  rw [theta, abs_of_nonneg hy]
  field_simp
  ring

/-- Lemma `lem:theta` (1), `y < 0`. -/
theorem theta_of_neg {y : ℝ} (hy : y < 0) : theta y = 1 / (2 * (1 - y)) := by
  have h1 : (1 - y) ≠ 0 := (by linarith : (0 : ℝ) < 1 - y).ne'
  have h2 : (1 + -y) ≠ 0 := (by linarith : (0 : ℝ) < 1 + -y).ne'
  rw [theta, abs_of_neg hy]
  field_simp
  ring

/-- Lemma `lem:theta` (2). -/
theorem theta_pos (y : ℝ) : 0 < theta y := by
  have h1 : 0 < 1 + |y| := by positivity
  have h2 : -1 < y / (1 + |y|) := by
    rw [lt_div_iff₀ h1]
    linarith [neg_abs_le y]
  rw [theta]
  linarith

/-- Lemma `lem:theta` (2). -/
theorem theta_lt_one (y : ℝ) : theta y < 1 := by
  have h1 : 0 < 1 + |y| := by positivity
  have h2 : y / (1 + |y|) < 1 := by
    rw [div_lt_iff₀ h1]
    linarith [le_abs_self y]
  rw [theta]
  linarith

/-- Lemma `lem:theta` (2). -/
theorem theta_strictMono : StrictMono theta := by
  intro y y' hyy'
  rcases lt_or_ge y 0 with hy | hy
  · rcases lt_or_ge y' 0 with hy' | hy'
    · rw [theta_of_neg hy, theta_of_neg hy']
      apply one_div_lt_one_div_of_lt <;> linarith
    · rw [theta_of_neg hy, theta_of_nonneg hy']
      have h1 : 1 / (2 * (1 - y)) < 1 / 2 := by
        apply one_div_lt_one_div_of_lt <;> linarith
      have h2 : 1 / (2 * (1 + y')) ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le <;> linarith
      linarith
  · have hy' : 0 ≤ y' := hy.trans hyy'.le
    rw [theta_of_nonneg hy, theta_of_nonneg hy']
    have h : 1 / (2 * (1 + y')) < 1 / (2 * (1 + y)) := by
      apply one_div_lt_one_div_of_lt <;> linarith
    linarith

/-- Lemma `lem:theta` (3). -/
theorem squeeze_mem_Ioo {a b : ℝ} (hab : a < b) (y : ℝ) : squeeze a b y ∈ Ioo a b := by
  have h1 := mul_pos (sub_pos.2 hab) (theta_pos y)
  have h2 := mul_lt_mul_of_pos_left (theta_lt_one y) (sub_pos.2 hab)
  rw [squeeze]
  constructor <;> linarith

/-- Lemma `lem:theta` (3). -/
theorem squeeze_strictMono {a b : ℝ} (hab : a < b) : StrictMono (squeeze a b) := fun _ _ h ↦ by
  have := mul_lt_mul_of_pos_left (theta_strictMono h) (sub_pos.2 hab)
  unfold squeeze
  linarith

/-- The inverse `k_{a,b}(z) = s / (1 - |s|)` of the squeeze map, where
`s = 2 (z - a) / (b - a) - 1` (Lemma `lem:theta-inv`). -/
noncomputable def unsqueeze (a b z : ℝ) : ℝ :=
  (2 * (z - a) / (b - a) - 1) / (1 - |2 * (z - a) / (b - a) - 1|)

/-- For `z ∈ (a, b)`, the number `s = 2 (z - a) / (b - a) - 1` lies in `(-1, 1)`. -/
theorem abs_unsqueeze_aux_lt_one {a b z : ℝ} (hab : a < b) (hz : z ∈ Ioo a b) :
    |2 * (z - a) / (b - a) - 1| < 1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have h2 : 0 < 2 * (z - a) / (b - a) := div_pos (by linarith [hz.1]) hba
  have h3 : 2 * (z - a) / (b - a) < 2 := by
    rw [div_lt_iff₀ hba]
    linarith [hz.2]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Lemma `lem:theta-inv` (1). -/
theorem unsqueeze_squeeze {a b : ℝ} (hab : a < b) (y : ℝ) :
    unsqueeze a b (squeeze a b y) = y := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have h1 : 0 < 1 + |y| := by positivity
  have h1' : 1 + |y| ≠ 0 := h1.ne'
  have hs : 2 * (squeeze a b y - a) / (b - a) - 1 = y / (1 + |y|) := by
    rw [squeeze, theta]
    field_simp
    ring
  have habs : |y / (1 + |y|)| = |y| / (1 + |y|) := by
    rw [abs_div, abs_of_pos h1]
  have hden : 1 - |y| / (1 + |y|) = 1 / (1 + |y|) := by
    field_simp
    ring
  rw [unsqueeze, hs, habs, hden]
  field_simp

/-- Lemma `lem:theta-inv` (2). -/
theorem squeeze_unsqueeze {a b : ℝ} (hab : a < b) {z : ℝ} (hz : z ∈ Ioo a b) :
    squeeze a b (unsqueeze a b z) = z := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * (z - a) / (b - a) - 1 := ⟨_, rfl⟩
  have hs1 : |s| < 1 := hs ▸ abs_unsqueeze_aux_lt_one hab hz
  have hd : 0 < 1 - |s| := by linarith
  have hd' : 1 - |s| ≠ 0 := hd.ne'
  have hk : unsqueeze a b z = s / (1 - |s|) := by
    rw [hs]
    rfl
  have habs : |s / (1 - |s|)| = |s| / (1 - |s|) := by
    rw [abs_div, abs_of_pos hd]
  have hden : 1 + |s| / (1 - |s|) = 1 / (1 - |s|) := by
    field_simp
    ring
  have key : s / (1 - |s|) / (1 + |s / (1 - |s|)|) = s := by
    rw [habs, hden]
    field_simp
  rw [hk, squeeze, theta, key, hs]
  field_simp
  ring

/-- Lemma `lem:theta-inv` (3). -/
theorem continuousOn_unsqueeze {a b : ℝ} (hab : a < b) :
    ContinuousOn (unsqueeze a b) (Ioo a b) := by
  have hs : Continuous fun z : ℝ ↦ 2 * (z - a) / (b - a) - 1 := by fun_prop
  change ContinuousOn
    (fun z ↦ (2 * (z - a) / (b - a) - 1) / (1 - |2 * (z - a) / (b - a) - 1|)) (Ioo a b)
  refine hs.continuousOn.div (continuous_const.sub hs.abs).continuousOn fun z hz ↦ ?_
  exact (sub_pos.2 (abs_unsqueeze_aux_lt_one hab hz)).ne'

/-- Lemma `lem:theta-open`: images of open sets under `H(x)_j = h_{a,b}(x_j)`. -/
theorem isOpen_image_squeeze_pi {a b : ℝ} (hab : a < b) {ι : Type*} [Finite ι]
    {W : Set (ι → ℝ)} (hW : IsOpen W) :
    IsOpen ((fun (x : ι → ℝ) (j : ι) ↦ squeeze a b (x j)) '' W) ∧
      (fun (x : ι → ℝ) (j : ι) ↦ squeeze a b (x j)) '' W ⊆ univ.pi (fun _ ↦ Ioo a b) ∧
      W = (fun (x : ι → ℝ) (j : ι) ↦ squeeze a b (x j)) ⁻¹'
        ((fun (x : ι → ℝ) (j : ι) ↦ squeeze a b (x j)) '' W) := by
  set H : (ι → ℝ) → ι → ℝ := fun x j ↦ squeeze a b (x j) with hH
  set K : (ι → ℝ) → ι → ℝ := fun z j ↦ unsqueeze a b (z j) with hK
  have hKH : ∀ x, K (H x) = x := fun x ↦ funext fun j ↦ unsqueeze_squeeze hab (x j)
  have hHmem : ∀ x, H x ∈ univ.pi fun _ ↦ Ioo a b := fun x j _ ↦ squeeze_mem_Ioo hab (x j)
  -- `H(W) = (a, b)^ι ∩ K⁻¹(W)`
  have himage : H '' W = univ.pi (fun _ ↦ Ioo a b) ∩ K ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hHmem x, by simpa only [mem_preimage, hKH] using hx⟩
    · rintro ⟨hz, hKz⟩
      refine ⟨K z, hKz, funext fun j ↦ squeeze_unsqueeze hab (hz j (mem_univ j))⟩
  have hopen : IsOpen (univ.pi fun _ : ι ↦ Ioo a b) :=
    isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
  have hKcont : ContinuousOn K (univ.pi fun _ ↦ Ioo a b) := by
    refine continuousOn_pi.2 fun j ↦ ?_
    exact (continuousOn_unsqueeze hab).comp (continuous_apply j).continuousOn
      fun z hz ↦ hz j (mem_univ j)
  refine ⟨?_, ?_, ?_⟩
  · rw [himage]
    exact hKcont.isOpen_inter_preimage hopen hW
  · rintro _ ⟨x, -, rfl⟩
    exact hHmem x
  · ext x
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x', hx', hHx⟩
      have : x' = x := by rw [← hKH x', hHx, hKH]
      exact this ▸ hx'

end FHW
