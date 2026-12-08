import Mathlib
import FHW.Main

/-!
# Expansions of the real field: defining `ℤ` (Chapter 11, Sections 11.1–11.5)
-/

namespace FHW

open Set

/-! ### Setting -/

/-- `S` expands the real field: the graphs of `+` and `·` are definable
(Definition `def:field`). -/
structure DefStructure.ExpandsField (S : DefStructure) : Prop where
  /-- The graph of addition is definable. -/
  def_add : S.Def {x : Fin 3 → ℝ | x 2 = x 0 + x 1}
  /-- The graph of multiplication is definable. -/
  def_mul : S.Def {x : Fin 3 → ℝ | x 2 = x 0 * x 1}

/-- `D` is a dense ω-orderable set for `S` (Definition `def:dense-omega`). -/
structure DefStructure.IsDenseOmegaOrderable (S : DefStructure) (D : Set ℝ) : Prop where
  /-- (D1) `D` is definable. -/
  def_D : S.Def {x : Fin 1 → ℝ | x 0 ∈ D}
  /-- (D2) `D` is dense in some interval `(u, v)` with `u < v`. -/
  dense : ∃ u v : ℝ, u < v ∧ ∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo u v → (D ∩ Ioo a b).Nonempty
  /-- (D3) There is a definable ω-order on `D`. -/
  omega : ∃ prec : ℝ → ℝ → Prop, IsOmegaOrder D prec ∧ S.Def {x : Fin 2 → ℝ | prec (x 0) (x 1)}

/-- Lemma `lem:fhw-dense`: agreement with Definition 3.1 of Fornasiero–Hieronymi–Walsberg. -/
theorem DefStructure.isDenseOmegaOrderable_of {S : DefStructure} {D V : Set ℝ}
    {lhd : ℝ → ℝ → Prop} (hD : S.Def {x : Fin 1 → ℝ | x 0 ∈ D}) (hV_open : IsOpen V)
    (hV_ne : V.Nonempty)
    (hdense : ∀ a b : ℝ, a < b → Ioo a b ⊆ V → (D ∩ Ioo a b).Nonempty)
    (hlhd : S.Def {x : Fin 2 → ℝ | lhd (x 0) (x 1)})
    (horder : ∃ μ : ℝ → ℕ, BijOn μ D univ ∧ ∀ x ∈ D, ∀ y ∈ D, (lhd x y ↔ μ x < μ y)) :
    S.IsDenseOmegaOrderable D := by
  obtain ⟨u, hu⟩ := hV_ne
  obtain ⟨v, huv, hUV⟩ := exists_Icc_subset_of_isOpen hV_open hu
  obtain ⟨hω, -⟩ := isOmegaOrder_restrict horder
  refine ⟨hD, ⟨u, v, huv, fun a b hab hsub ↦
    hdense a b hab (hsub.trans (Ioo_subset_Icc_self.trans hUV))⟩, ⟨_, hω, ?_⟩⟩
  exact ((DefPred.mem hD 0).and ((DefPred.mem hD 1).and (DefPred.prec hlhd 0 1))).of_iff
    fun _ ↦ Iff.rfl

/-! ### Polynomial predicates -/

/-- Lemma `lem:poly-graph`: the graph `y = p(x)` of a polynomial, with `y` the variable `none`. -/
protected theorem DefStructure.DefPred.eq_eval {S : DefStructure} (hS : S.ExpandsField)
    {ι : Type} [Finite ι] (p : MvPolynomial ι ℝ) :
    S.DefPred fun x : Option ι → ℝ ↦ x none = MvPolynomial.eval (x ∘ some) p := by
  refine MvPolynomial.induction_on
    (motive := fun p ↦ S.DefPred fun x : Option ι → ℝ ↦ x none = MvPolynomial.eval (x ∘ some) p)
    p ?_ ?_ ?_
  · -- constants
    intro a
    exact (DefPred.eq_const none a).of_iff fun x ↦ by simp
  · -- sums: `y = q(x) + r(x)` iff `∃ s t, s = q(x) ∧ t = r(x) ∧ y = s + t`;
    -- in `Option (Option (Option ι))`, `none` is `t` and `some none` is `s`
    intro q r hq hr
    have hA := hq.reindex (Option.elim' (some none) (fun i ↦ some (some (some i))) :
      Option ι → Option (Option (Option ι)))
    have hB := hr.reindex
      (Option.elim' none (fun i ↦ some (some (some i))) : Option ι → Option (Option (Option ι)))
    have hC : S.DefPred fun w : Option (Option (Option ι)) → ℝ ↦
        w (some (some none)) = w (some none) + w none :=
      ((show S.DefPred fun x : Fin 3 → ℝ ↦ x 2 = x 0 + x 1 from hS.def_add).reindex
        ![some none, none, some (some none)]).of_iff fun _ ↦ Iff.rfl
    refine (DefPred.exists_option (DefPred.exists_option ((hA.and hB).and hC))).of_iff
      fun x ↦ ?_
    change (∃ s t, (s = MvPolynomial.eval (x ∘ some) q ∧ t = MvPolynomial.eval (x ∘ some) r) ∧
      x none = s + t) ↔ _
    rw [map_add]
    constructor
    · rintro ⟨s, t, ⟨rfl, rfl⟩, h⟩
      exact h
    · intro h
      exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  · -- products with a variable: `y = q(x) * x_i` iff `∃ s, s = q(x) ∧ y = s * x_i`
    intro q i hq
    have hA := hq.reindex
      (Option.elim' none (fun j ↦ some (some j)) : Option ι → Option (Option ι))
    have hC : S.DefPred fun w : Option (Option ι) → ℝ ↦
        w (some none) = w none * w (some (some i)) :=
      ((show S.DefPred fun x : Fin 3 → ℝ ↦ x 2 = x 0 * x 1 from hS.def_mul).reindex
        ![none, some (some i), some none]).of_iff fun _ ↦ Iff.rfl
    refine (DefPred.exists_option (hA.and hC)).of_iff fun x ↦ ?_
    change (∃ s, s = MvPolynomial.eval (x ∘ some) q ∧ x none = s * x (some i)) ↔ _
    rw [map_mul, MvPolynomial.eval_X]
    constructor
    · rintro ⟨s, rfl, h⟩
      exact h
    · intro h
      exact ⟨_, rfl, h⟩

/-- A definable binary relation between the values of two polynomials is definable. -/
private theorem DefStructure.DefPred.poly_rel {S : DefStructure} (hS : S.ExpandsField)
    {α : Type} [Finite α] {R : ℝ → ℝ → Prop} (hR : S.DefPred fun x : Fin 2 → ℝ ↦ R (x 0) (x 1))
    (p q : MvPolynomial α ℝ) :
    S.DefPred fun x : α → ℝ ↦ R (MvPolynomial.eval x p) (MvPolynomial.eval x q) := by
  -- in `Option (Option α)`, `none` is `t = q(x)` and `some none` is `s = p(x)`
  have hP := (DefStructure.DefPred.eq_eval hS p).reindex
    (Option.elim' (some none) (fun a ↦ some (some a)) : Option α → Option (Option α))
  have hQ := (DefStructure.DefPred.eq_eval hS q).reindex
    (Option.elim' none (fun a ↦ some (some a)) : Option α → Option (Option α))
  have hR' := hR.reindex ![(some none : Option (Option α)), none]
  refine (DefPred.exists_option (DefPred.exists_option ((hP.and hQ).and hR'))).of_iff
    fun x ↦ ?_
  change (∃ s t, (s = MvPolynomial.eval x p ∧ t = MvPolynomial.eval x q) ∧ R s t) ↔ _
  constructor
  · rintro ⟨s, t, ⟨rfl, rfl⟩, h⟩
    exact h
  · intro h
    exact ⟨_, _, ⟨rfl, rfl⟩, h⟩

/-- Lemma `lem:poly`: polynomial equations. -/
protected theorem DefStructure.DefPred.poly_eq {S : DefStructure} (hS : S.ExpandsField)
    {α : Type} [Finite α] (p q : MvPolynomial α ℝ) :
    S.DefPred fun x : α → ℝ ↦ MvPolynomial.eval x p = MvPolynomial.eval x q :=
  DefStructure.DefPred.poly_rel hS (R := fun s t ↦ s = t) (DefPred.eq 0 1) p q

/-- Lemma `lem:poly`: strict polynomial inequalities. -/
protected theorem DefStructure.DefPred.poly_lt {S : DefStructure} (hS : S.ExpandsField)
    {α : Type} [Finite α] (p q : MvPolynomial α ℝ) :
    S.DefPred fun x : α → ℝ ↦ MvPolynomial.eval x p < MvPolynomial.eval x q :=
  DefStructure.DefPred.poly_rel hS (R := fun s t ↦ s < t) (DefPred.lt 0 1) p q

/-- Lemma `lem:poly`: weak polynomial inequalities. -/
protected theorem DefStructure.DefPred.poly_le {S : DefStructure} (hS : S.ExpandsField)
    {α : Type} [Finite α] (p q : MvPolynomial α ℝ) :
    S.DefPred fun x : α → ℝ ↦ MvPolynomial.eval x p ≤ MvPolynomial.eval x q :=
  DefStructure.DefPred.poly_rel hS (R := fun s t ↦ s ≤ t) (DefPred.le 0 1) p q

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

/-- The equation `z = h_{a,b}(y)` as a disjunction of polynomial conditions. -/
theorem squeeze_eq_iff (a b y z : ℝ) : z = squeeze a b y ↔
    (0 ≤ y ∧ 2 * (z - a) * (1 + y) = (b - a) * (1 + 2 * y)) ∨
      (y < 0 ∧ 2 * (z - a) * (1 - y) = b - a) := by
  rcases lt_or_ge y 0 with hy | hy
  · have h1 : (1 - y) ≠ 0 := (by linarith : (0 : ℝ) < 1 - y).ne'
    simp only [squeeze, theta_of_neg hy, hy, not_le.2 hy, false_and, true_and, false_or]
    constructor
    · intro h
      rw [h]
      field_simp
      ring
    · intro h
      field_simp
      linarith
  · have h1 : (1 + y) ≠ 0 := (by linarith : (0 : ℝ) < 1 + y).ne'
    simp only [squeeze, theta_of_nonneg hy, hy, not_lt.2 hy, false_and, true_and, or_false]
    constructor
    · intro h
      rw [h]
      field_simp
      ring
    · intro h
      field_simp
      linarith

/-- Lemma `lem:theta-def`: the squeeze map is definable. -/
protected theorem DefStructure.DefPred.squeeze {S : DefStructure} (hS : S.ExpandsField)
    {α : Type} [Finite α] (i j k l : α) :
    S.DefPred fun x : α → ℝ ↦ x l = FHW.squeeze (x i) (x j) (x k) := by
  open MvPolynomial in
  have h := ((DefPred.poly_le hS 0 (X k)).and
      (DefPred.poly_eq hS (2 * (X l - X i) * (1 + X k)) ((X j - X i) * (1 + 2 * X k)))).or
    ((DefPred.poly_lt hS (X k) 0).and
      (DefPred.poly_eq hS (2 * (X l - X i) * (1 - X k)) (X j - X i)))
  refine h.of_iff fun x ↦ ?_
  simp only [map_zero, map_mul, map_sub, map_add, map_one, map_ofNat, MvPolynomial.eval_X]
  exact (squeeze_eq_iff (x i) (x j) (x k) (x l)).symm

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

/-! ### The decoding function -/

/-- The set `S(c, a, b, d) = {e | e ⪯ d ∧ h_{a,b}(e) ≤ c}` (Definition `def:gfield`). -/
def gFieldSet (D : Set ℝ) (prec : ℝ → ℝ → Prop) (c a b d : ℝ) : Set ℝ :=
  {e | Preceq D prec e d ∧ squeeze a b e ≤ c}

open scoped Classical in
/-- The decoding function `g` for the field (Definition `def:gfield`): the largest element of
`S(c, a, b, d)` if `a < b` and `S(c, a, b, d)` is nonempty, and `d` otherwise. The largest
element is taken as `sSup`, which is the maximum of a finite nonempty set. -/
noncomputable def gField (D : Set ℝ) (prec : ℝ → ℝ → Prop) (c a b d : ℝ) : ℝ :=
  if a < b ∧ (gFieldSet D prec c a b d).Nonempty then sSup (gFieldSet D prec c a b d) else d

/-- Lemma `lem:gfield-spec`. -/
theorem gField_spec {D : Set ℝ} {prec : ℝ → ℝ → Prop} (hω : IsOmegaOrder D prec)
    (c a b d : ℝ) :
    (a < b ∧ (gFieldSet D prec c a b d).Nonempty →
        gField D prec c a b d ∈ gFieldSet D prec c a b d ∧
          ∀ e ∈ gFieldSet D prec c a b d, e ≤ gField D prec c a b d) ∧
      (¬(a < b ∧ (gFieldSet D prec c a b d).Nonempty) → gField D prec c a b d = d) ∧
      (d ∈ D → gField D prec c a b d ∈ D) := by
  have hfin : (gFieldSet D prec c a b d).Finite :=
    (hω.initSeg_finite d).subset fun _ he ↦ he.1
  have h1 : a < b ∧ (gFieldSet D prec c a b d).Nonempty →
      gField D prec c a b d ∈ gFieldSet D prec c a b d ∧
        ∀ e ∈ gFieldSet D prec c a b d, e ≤ gField D prec c a b d := by
    intro hc
    rw [gField, ite_eq_left hc]
    exact ⟨hc.2.csSup_mem hfin, fun e he ↦ le_csSup hfin.bddAbove he⟩
  have h2 : ¬(a < b ∧ (gFieldSet D prec c a b d).Nonempty) → gField D prec c a b d = d := by
    intro hc
    rw [gField, ite_eq_right hc]
  refine ⟨h1, h2, fun hd ↦ ?_⟩
  by_cases hc : a < b ∧ (gFieldSet D prec c a b d).Nonempty
  · exact (hω.preceq_iff.1 (h1 hc).1.1).1
  · rw [h2 hc]
    exact hd

/-- `y = g(c, a, b, d)` in terms of `S(c, a, b, d)` (the claim in the proof of
Lemma `lem:gfield-def`). -/
theorem gField_eq_iff {D : Set ℝ} {prec : ℝ → ℝ → Prop} (hω : IsOmegaOrder D prec)
    (c a b d y : ℝ) :
    y = gField D prec c a b d ↔
      ((a < b ∧ (gFieldSet D prec c a b d).Nonempty) →
        y ∈ gFieldSet D prec c a b d ∧ ∀ e ∈ gFieldSet D prec c a b d, e ≤ y) ∧
      (¬(a < b ∧ (gFieldSet D prec c a b d).Nonempty) → y = d) := by
  obtain ⟨h1, h2, -⟩ := gField_spec hω c a b d
  constructor
  · rintro rfl
    exact ⟨h1, h2⟩
  · rintro ⟨hpos, hneg⟩
    by_cases hc : a < b ∧ (gFieldSet D prec c a b d).Nonempty
    · obtain ⟨hy, hymax⟩ := hpos hc
      obtain ⟨hg, hgmax⟩ := h1 hc
      exact le_antisymm (hgmax _ hy) (hymax _ hg)
    · rw [h2 hc]
      exact hneg hc

open DefStructure in
/-- Membership in `S(c, a, b, d)` is definable. -/
theorem defPred_mem_gFieldSet {S : DefStructure} (hS : S.ExpandsField) {D : Set ℝ}
    {prec : ℝ → ℝ → Prop} (hD : S.Def {x : Fin 1 → ℝ | x 0 ∈ D})
    (hprec : S.Def {x : Fin 2 → ℝ | prec (x 0) (x 1)}) {α : Type} [Finite α] (c a b d e : α) :
    S.DefPred fun x : α → ℝ ↦ x e ∈ gFieldSet D prec (x c) (x a) (x b) (x d) := by
  refine ((DefPred.preceq hD hprec e d).and (DefPred.exists_option
    ((DefPred.squeeze hS (some a) (some b) (some e) none).and
      (DefPred.le none (some c))))).of_iff fun x ↦ ?_
  change (Preceq D prec (x e) (x d) ∧ ∃ z, z = squeeze (x a) (x b) (x e) ∧ z ≤ x c) ↔
    Preceq D prec (x e) (x d) ∧ squeeze (x a) (x b) (x e) ≤ x c
  constructor
  · rintro ⟨h1, z, rfl, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, _, rfl, h2⟩

/-- Lemma `lem:gfield-def`: the graph of `g` is definable. -/
theorem def_graph_gField {S : DefStructure} (hS : S.ExpandsField) {D : Set ℝ}
    {prec : ℝ → ℝ → Prop} (hD : S.Def {x : Fin 1 → ℝ | x 0 ∈ D}) (hω : IsOmegaOrder D prec)
    (hprec : S.Def {x : Fin 2 → ℝ | prec (x 0) (x 1)}) :
    S.Def {x : Fin 5 → ℝ | x 3 ∈ D ∧ x 4 = gField D prec (x 0) (x 1) (x 2) (x 3)} := by
  -- variables `(c, a, b, d, y) = (x 0, …, x 4)`; the bound `e` is `none : Option (Fin 5)`
  have hσ := defPred_mem_gFieldSet hS hD hprec (some 0) (some 1) (some 2) (some 3)
    (none : Option (Fin 5))
  have hΦ := (DefStructure.DefPred.lt (S := S) (1 : Fin 5) 2).and
    (DefStructure.DefPred.exists_option hσ)
  have hΨ := (defPred_mem_gFieldSet hS hD hprec (0 : Fin 5) 1 2 3 4).and
    (DefStructure.DefPred.forall_option (hσ.imp (DefStructure.DefPred.le none (some 4))))
  have h := (DefStructure.DefPred.mem hD (3 : Fin 5)).and
    ((hΦ.imp hΨ).and (hΦ.not.imp (DefStructure.DefPred.eq 4 3)))
  change S.DefPred fun x : Fin 5 → ℝ ↦ x 3 ∈ D ∧ x 4 = gField D prec (x 0) (x 1) (x 2) (x 3)
  exact h.of_iff fun x ↦ and_congr_right fun _ ↦
    (gField_eq_iff hω (x 0) (x 1) (x 2) (x 3) (x 4)).symm

/-- Lemma `lem:gfield-interval`: `g` takes the value `e` on an open interval. -/
theorem gField_eq_on_Ioo {D : Set ℝ} {prec : ℝ → ℝ → Prop} (hω : IsOmegaOrder D prec)
    {a b d e : ℝ} (hab : a < b) (hed : Preceq D prec e d) :
    ∃ κ μ, κ < μ ∧ Ioo κ μ ⊆ Ioo a b ∧ ∀ c ∈ Ioo κ μ, gField D prec c a b d = e := by
  -- `μ` is the least element of `{b} ∪ {h_{a,b}(e') | e' ⪯ d, e < e'}`
  have hsub : {e' | e' ∈ initSeg D prec d ∧ e < e'} ⊆ initSeg D prec d := fun _ he' ↦ he'.1
  have hTfin : (insert b (squeeze a b '' {e' | e' ∈ initSeg D prec d ∧ e < e'})).Finite :=
    (((hω.initSeg_finite d).subset hsub).image _).insert b
  obtain ⟨μ, hμT, hμmin⟩ := Set.exists_min_image _ id hTfin ⟨b, mem_insert _ _⟩
  have hκ := squeeze_mem_Ioo hab e
  have hμb : μ ≤ b := hμmin b (mem_insert _ _)
  have hκμ : squeeze a b e < μ := by
    rcases hμT with rfl | ⟨e', he', rfl⟩
    · exact hκ.2
    · exact squeeze_strictMono hab he'.2
  refine ⟨squeeze a b e, μ, hκμ, Ioo_subset_Ioo hκ.1.le hμb, fun c hc ↦ ?_⟩
  have hmem : e ∈ gFieldSet D prec c a b d := ⟨hed, hc.1.le⟩
  obtain ⟨hg, hgmax⟩ := (gField_spec hω c a b d).1 ⟨hab, e, hmem⟩
  refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (hgmax e hmem)
  have h1 : squeeze a b (gField D prec c a b d) ∈
      insert b (squeeze a b '' {e' | e' ∈ initSeg D prec d ∧ e < e'}) :=
    mem_insert_of_mem _ ⟨_, ⟨hg.1, hlt⟩, rfl⟩
  have h2 : μ ≤ squeeze a b (gField D prec c a b d) := hμmin _ h1
  have h3 : squeeze a b (gField D prec c a b d) ≤ c := hg.2
  linarith [hc.2]

/-- Lemma `lem:gfield-interval`: `g` satisfies hypothesis (H4). -/
theorem interior_gField_nonempty {D : Set ℝ} {prec : ℝ → ℝ → Prop} (hω : IsOmegaOrder D prec)
    {a b d e : ℝ} (hab : a < b) (hed : Preceq D prec e d) :
    (interior ({c | gField D prec c a b d = e} ∩ Ioo a b)).Nonempty := by
  obtain ⟨κ, μ, hκμ, hsub, heq⟩ := gField_eq_on_Ioo hω hab hed
  obtain ⟨c, hc⟩ := nonempty_Ioo.2 hκμ
  have hsub' : Ioo κ μ ⊆ {c | gField D prec c a b d = e} ∩ Ioo a b :=
    fun c' hc' ↦ ⟨heq c' hc', hsub hc'⟩
  exact ⟨c, interior_maximal hsub' isOpen_Ioo hc⟩

/-- Lemma `lem:field-hyp`: `Hyp` holds for `S`, `U = (u, v)`, `D`, `≺` and `g`, where `D`
satisfies (D1), (D2) for `u < v`, and (D3) for `≺`. -/
theorem hyp_gField {S : DefStructure} (hS : S.ExpandsField) {D : Set ℝ} {prec : ℝ → ℝ → Prop}
    {u v : ℝ} (hD : S.Def {x : Fin 1 → ℝ | x 0 ∈ D}) (huv : u < v)
    (hdense : ∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo u v → (D ∩ Ioo a b).Nonempty)
    (hω : IsOmegaOrder D prec) (hprec : S.Def {x : Fin 2 → ℝ | prec (x 0) (x 1)}) :
    Hyp S (Ioo u v) D prec (gField D prec) where
  isOpen_U := isOpen_Ioo
  ordConnected_U := ordConnected_Ioo
  nonempty_U := nonempty_Ioo.2 huv
  omega := hω
  dense a b hab hsub := by
    rw [inter_comm]
    exact hdense a b hab hsub
  g_mem c a b d hd := (gField_spec hω c a b d).2.2 hd
  interior_nonempty _ _ _ _ hab _ _ hed := interior_gField_nonempty hω hab hed
  def_D := hD
  def_prec := hprec
  def_graph := def_graph_gField hS hD hω hprec

/-! ### The integers and the open sets -/

/-- Lemma `lem:harmonic`: with `p n = u + (v - u) / n`, the set `P = {p n | n ≥ 2}` is the
complement in `(u, v)` of the open set `W = (p 2, v) ∪ ⋃_{n ≥ 2} (p (n + 1), p n)`. -/
theorem harmonic_gaps {u v : ℝ} (huv : u < v) :
    let p : ℕ → ℝ := fun n ↦ u + (v - u) / n
    let P : Set ℝ := p '' Ici 2
    let W : Set ℝ := Ioo (p 2) v ∪ ⋃ n ∈ Ici 2, Ioo (p (n + 1)) (p n)
    IsOpen W ∧ W ⊆ Ioo u v ∧ P ⊆ Ioo u v ∧ P = Ioo u v \ W := by
  intro p P W
  have hvu : 0 < v - u := sub_pos.2 huv
  have hp : ∀ n : ℕ, p n = u + (v - u) / n := fun _ ↦ rfl
  have hcast : ∀ n : ℕ, 1 ≤ n → (0 : ℝ) < n := fun n hn ↦ Nat.cast_pos.2 (by omega)
  have hp1 : p 1 = v := by
    rw [hp, Nat.cast_one, div_one]
    ring
  have hgt : ∀ n : ℕ, 1 ≤ n → u < p n := fun n hn ↦ by
    rw [hp]
    linarith [div_pos hvu (hcast n hn)]
  -- `p` is strictly decreasing on `n ≥ 1`
  have hanti : ∀ m n : ℕ, 1 ≤ m → m < n → p n < p m := fun m n hm hmn ↦ by
    have h : (v - u) / n < (v - u) / m := by
      rw [div_lt_div_iff₀ (hcast n (by omega)) (hcast m hm)]
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.2 hmn) hvu
    rw [hp, hp]
    linarith
  have hanti' : ∀ m n : ℕ, 1 ≤ m → m ≤ n → p n ≤ p m := fun m n hm hmn ↦ by
    rcases hmn.lt_or_eq with h | rfl
    · exact (hanti m n hm h).le
    · exact le_rfl
  have hltv : ∀ n : ℕ, 2 ≤ n → p n < v := fun n hn ↦ by
    rw [← hp1]
    exact hanti 1 n le_rfl (by omega)
  have hWsub : W ⊆ Ioo u v := by
    rintro x (hx | hx)
    · exact ⟨(hgt 2 (by norm_num)).trans hx.1, hx.2⟩
    · obtain ⟨n, hn, hx⟩ := mem_iUnion₂.1 hx
      have hn' : 2 ≤ n := hn
      exact ⟨(hgt (n + 1) (by omega)).trans hx.1, hx.2.trans (hltv n hn')⟩
  have hPsub : P ⊆ Ioo u v := by
    rintro _ ⟨n, hn, rfl⟩
    have hn' : 2 ≤ n := hn
    exact ⟨hgt n (by omega), hltv n hn'⟩
  refine ⟨isOpen_Ioo.union (isOpen_biUnion fun _ _ ↦ isOpen_Ioo), hWsub, hPsub, ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨hPsub hx, ?_⟩
    obtain ⟨n, hn, rfl⟩ := hx
    have hn' : 2 ≤ n := hn
    rintro (hx | hx)
    · exact not_lt.2 (hanti' 2 n (by norm_num) hn') hx.1
    · obtain ⟨m, hm, hx⟩ := mem_iUnion₂.1 hx
      have hm' : 2 ≤ m := hm
      rcases le_or_gt n m with h | h
      · exact not_lt.2 (hanti' n m (by omega) h) hx.2
      · exact not_lt.2 (hanti' (m + 1) n (by omega) (by omega)) hx.1
  · rintro ⟨hx, hxW⟩
    have hy : 0 < x - u := sub_pos.2 hx.1
    have hxp2 : x ≤ p 2 := not_lt.1 fun h ↦ hxW (Or.inl ⟨h, hx.2⟩)
    rw [hp] at hxp2
    push_cast at hxp2
    have hr2 : (2 : ℝ) ≤ (v - u) / (x - u) := by
      rw [le_div_iff₀ hy]
      linarith
    -- `n = ⌊(v - u) / (x - u)⌋₊` satisfies `p (n + 1) < x ≤ p n`
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊(v - u) / (x - u)⌋₊ := ⟨_, rfl⟩
    have hn2 : 2 ≤ n := by
      rw [hn]
      exact Nat.le_floor (by exact_mod_cast hr2)
    have hn0 : (0 : ℝ) < n := hcast n (by omega)
    have hnr : (n : ℝ) ≤ (v - u) / (x - u) := by
      rw [hn]
      exact Nat.floor_le (div_nonneg hvu.le hy.le)
    have hrn : (v - u) / (x - u) < n + 1 := by
      rw [hn]
      exact Nat.lt_floor_add_one _
    have h1 : (n : ℝ) * (x - u) ≤ v - u := (le_div_iff₀ hy).1 hnr
    have h2 : v - u < (n + 1) * (x - u) := (div_lt_iff₀ hy).1 hrn
    have hxle : x ≤ p n := by
      rw [hp]
      have : x - u ≤ (v - u) / n := by
        rw [le_div_iff₀ hn0]
        linarith
      linarith
    have hxgt : p (n + 1) < x := by
      rw [hp]
      have : (v - u) / ((n + 1 : ℕ) : ℝ) < x - u := by
        rw [div_lt_iff₀ (hcast (n + 1) (by omega))]
        push_cast
        linarith
      linarith
    rcases hxle.lt_or_eq with hlt | heq
    · exact (hxW (Or.inr (mem_iUnion₂.2 ⟨n, hn2, hxgt, hlt⟩))).elim
    · exact ⟨n, hn2, heq.symm⟩

/-- Theorem `thm:field-Z`: the integers are definable. -/
theorem DefStructure.def_int {S : DefStructure} (hS : S.ExpandsField) {D : Set ℝ}
    (hD : S.IsDenseOmegaOrderable D) : S.Def {x : Fin 1 → ℝ | x 0 ∈ range ((↑) : ℤ → ℝ)} := by
  obtain ⟨u, v, huv, hdense⟩ := hD.dense
  obtain ⟨prec, hω, hprec⟩ := hD.omega
  have hyp := hyp_gField hS hD.def_D huv hdense hω hprec
  have hvu : 0 < v - u := sub_pos.2 huv
  -- every open subset of `(u, v)` is definable (Theorem `thm:main`)
  have hopen : ∀ X : Set ℝ, IsOpen X → X ⊆ Ioo u v →
      S.DefPred fun x : Fin 1 → ℝ ↦ x 0 ∈ X := fun X hX hXU ↦
    (prop_3_8 hyp).2 (Fin 1) {x | x 0 ∈ X}
      (hX.preimage (continuous_apply 0 : Continuous fun x : Fin 1 → ℝ ↦ x 0))
      fun x hx i _ ↦ by
        rw [Fin.fin_one_eq_zero i]
        exact hXU (hx : x 0 ∈ X)
  set p : ℕ → ℝ := fun n ↦ u + (v - u) / n
  set P : Set ℝ := p '' Ici 2
  set W : Set ℝ := Ioo (p 2) v ∪ ⋃ n ∈ Ici 2, Ioo (p (n + 1)) (p n)
  obtain ⟨hWo, hWsub, -, hPW⟩ : IsOpen W ∧ W ⊆ Ioo u v ∧ P ⊆ Ioo u v ∧ P = Ioo u v \ W :=
    harmonic_gaps huv
  have hp : ∀ n : ℕ, p n = u + (v - u) / n := fun _ ↦ rfl
  -- `P` is definable
  have hlo : S.DefPred fun x : Fin 1 → ℝ ↦ u < x 0 := by
    refine (DefPred.poly_lt hS (MvPolynomial.C u) (MvPolynomial.X 0)).of_iff fun x ↦ ?_
    simp only [MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hhi : S.DefPred fun x : Fin 1 → ℝ ↦ x 0 < v := by
    refine (DefPred.poly_lt hS (MvPolynomial.X 0) (MvPolynomial.C v)).of_iff fun x ↦ ?_
    simp only [MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hPdef : S.DefPred fun x : Fin 1 → ℝ ↦ x 0 ∈ P := by
    refine ((hlo.and hhi).and (hopen W hWo hWsub).not).of_iff fun x ↦ ?_
    rw [hPW]
    exact Iff.rfl
  -- `N₂ = {x | 0 < x ∧ ∃ q ∈ P, (q - u) x = v - u}` is `{n : ℕ | 2 ≤ n}`
  have hN : ∀ y : ℝ, (0 < y ∧ ∃ q, q ∈ P ∧ (q - u) * y = v - u) ↔ ∃ n : ℕ, 2 ≤ n ∧ y = n := by
    intro y
    constructor
    · rintro ⟨-, _, ⟨n, hn, rfl⟩, h⟩
      have hn' : 2 ≤ n := hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have e1 : (p n - u) * y = (v - u) / n * y := by
        rw [hp]
        ring
      rw [e1, div_mul_eq_mul_div, div_eq_iff hn0] at h
      exact ⟨n, hn', mul_left_cancel₀ hvu.ne' h⟩
    · rintro ⟨n, hn, rfl⟩
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      refine ⟨Nat.cast_pos.2 (by omega), p n, ⟨n, hn, rfl⟩, ?_⟩
      rw [hp, add_sub_cancel_left, div_mul_cancel₀ _ hn0]
  have hNdef : S.DefPred fun x : Fin 1 → ℝ ↦ 0 < x 0 ∧ ∃ q, q ∈ P ∧ (q - u) * x 0 = v - u := by
    refine ((DefPred.poly_lt hS 0 (MvPolynomial.X 0)).and (DefPred.exists_option
      ((hPdef.reindex fun _ ↦ (none : Option (Fin 1))).and
        (DefPred.poly_eq hS ((MvPolynomial.X none - MvPolynomial.C u) * MvPolynomial.X (some 0))
          (MvPolynomial.C (v - u)))))).of_iff fun x ↦ ?_
    simp only [map_zero, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact Iff.rfl
  -- `ℤ = {x | ∃ y ∈ N₂, y = x + 2 ∨ y = 2 - x}`
  have hZ := DefPred.exists_option ((hNdef.reindex fun _ ↦ (none : Option (Fin 1))).and
    ((DefPred.poly_eq hS (MvPolynomial.X none) (MvPolynomial.X (some 0) + 2)).or
      (DefPred.poly_eq hS (MvPolynomial.X none) (2 - MvPolynomial.X (some 0)))))
  change S.DefPred fun x : Fin 1 → ℝ ↦ x 0 ∈ range ((↑) : ℤ → ℝ)
  refine hZ.of_iff fun x ↦ ?_
  simp only [map_add, map_sub, map_ofNat, MvPolynomial.eval_X]
  change (∃ y : ℝ, (0 < y ∧ ∃ q, q ∈ P ∧ (q - u) * y = v - u) ∧ (y = x 0 + 2 ∨ y = 2 - x 0)) ↔ _
  constructor
  · rintro ⟨y, hy, h | h⟩
    · obtain ⟨n, -, rfl⟩ := (hN y).1 hy
      exact ⟨(n : ℤ) - 2, by push_cast; linarith⟩
    · obtain ⟨n, -, rfl⟩ := (hN y).1 hy
      exact ⟨2 - (n : ℤ), by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · refine ⟨x 0 + 2, (hN _).2 ⟨m + 2, by omega, ?_⟩, Or.inl rfl⟩
      rw [← hk]
      push_cast
      ring
    · refine ⟨2 - x 0, (hN _).2 ⟨m + 2, by omega, ?_⟩, Or.inr rfl⟩
      rw [← hk]
      push_cast
      ring

/-- Theorem `thm:field-open`: every open set is definable. -/
theorem DefStructure.def_isOpen {S : DefStructure} (hS : S.ExpandsField) {D : Set ℝ}
    (hD : S.IsDenseOmegaOrderable D) {ι : Type} [Finite ι] {W : Set (ι → ℝ)} (hW : IsOpen W) :
    S.Def W := by
  obtain ⟨u, v, huv, hdense⟩ := hD.dense
  obtain ⟨prec, hω, hprec⟩ := hD.omega
  have hyp := hyp_gField hS hD.def_D huv hdense hω hprec
  obtain ⟨hHo, hHsub, hpre⟩ := isOpen_image_squeeze_pi huv hW
  -- `H(W)` is definable (Theorem `thm:main`)
  have hHW : S.DefPred fun z : ι → ℝ ↦ z ∈ (fun (x : ι → ℝ) (j : ι) ↦ squeeze u v (x j)) '' W :=
    (prop_3_8 hyp).2 ι _ hHo hHsub
  -- `z_j = h_{u,v}(x_j)` for all `j`, with `x = inl`, `z = inr` and `(u, v)` substituted
  have hsq : S.DefPred fun w : (ι ⊕ ι) ⊕ Fin 2 → ℝ ↦
      ∀ j, w (.inl (.inr j)) = squeeze (w (.inr 0)) (w (.inr 1)) (w (.inl (.inl j))) :=
    DefPred.forall_finite fun j ↦ DefPred.squeeze hS _ _ _ _
  have h := DefPred.exists_sum ((hHW.reindex (Sum.inr : ι → ι ⊕ ι)).and
    (DefPred.subst_sum hsq ![u, v]))
  change S.DefPred fun x : ι → ℝ ↦ x ∈ W
  refine h.of_iff fun x ↦ ?_
  change (∃ z : ι → ℝ, z ∈ (fun (x : ι → ℝ) (j : ι) ↦ squeeze u v (x j)) '' W ∧
    ∀ j, z j = squeeze u v (x j)) ↔ x ∈ W
  constructor
  · rintro ⟨z, hz, hzj⟩
    rw [hpre, mem_preimage]
    convert hz using 1
    funext j
    exact (hzj j).symm
  · intro hx
    exact ⟨_, mem_image_of_mem _ hx, fun j ↦ rfl⟩

/-- Corollary `cor:field-fo`, first part: an expansion of the real field that defines a dense
ω-orderable set (in the sense of Fornasiero–Hieronymi–Walsberg) defines `ℤ`. -/
theorem def_int_firstOrder {L : FirstOrder.Language} [L.Structure ℝ]
    (hlt : (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1})
    (hadd : (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 2 = x 0 + x 1})
    (hmul : (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 2 = x 0 * x 1})
    {D V : Set ℝ} {lhd : ℝ → ℝ → Prop}
    (hD : (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ D})
    (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hdense : ∀ a b : ℝ, a < b → Ioo a b ⊆ V → (D ∩ Ioo a b).Nonempty)
    (hlhd : (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | lhd (x 0) (x 1)})
    (horder : ∃ μ : ℝ → ℕ, BijOn μ D univ ∧ ∀ x ∈ D, ∀ y ∈ D, (lhd x y ↔ μ x < μ y)) :
    (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ range ((↑) : ℤ → ℝ)} :=
  DefStructure.def_int (S := DefStructure.ofLanguage L hlt) ⟨hadd, hmul⟩
    (DefStructure.isDenseOmegaOrderable_of (S := DefStructure.ofLanguage L hlt) hD hV_open
      hV_ne hdense hlhd horder)

/-- Corollary `cor:field-fo`, second part: such an expansion defines every open subset of every
`ℝ^ι`, `ι` finite. -/
theorem def_isOpen_firstOrder {L : FirstOrder.Language} [L.Structure ℝ]
    (hlt : (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1})
    (hadd : (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 2 = x 0 + x 1})
    (hmul : (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 2 = x 0 * x 1})
    {D V : Set ℝ} {lhd : ℝ → ℝ → Prop}
    (hD : (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ D})
    (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hdense : ∀ a b : ℝ, a < b → Ioo a b ⊆ V → (D ∩ Ioo a b).Nonempty)
    (hlhd : (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | lhd (x 0) (x 1)})
    (horder : ∃ μ : ℝ → ℕ, BijOn μ D univ ∧ ∀ x ∈ D, ∀ y ∈ D, (lhd x y ↔ μ x < μ y))
    {ι : Type} [Finite ι] {W : Set (ι → ℝ)} (hW : IsOpen W) :
    (univ : Set ℝ).Definable L W :=
  DefStructure.def_isOpen (S := DefStructure.ofLanguage L hlt) ⟨hadd, hmul⟩
    (DefStructure.isDenseOmegaOrderable_of (S := DefStructure.ofLanguage L hlt) hD hV_open
      hV_ne hdense hlhd horder) hW

end FHW
