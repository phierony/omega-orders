import Mathlib
import FHW.Field
import FHW.Analysis.DiscreteSets

namespace FHW

open Set

variable {ι : Type} [Fintype ι]
variable {D : Set (ι → ℝ)} {x : ι → ℝ}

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
