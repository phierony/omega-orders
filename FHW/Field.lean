import Mathlib
import FHW.Main
import FHW.Definability.DenseOmega
import FHW.Definability.Field
import FHW.RealField.Squeeze
import FHW.RealField.Decoding

namespace FHW

open Set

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
