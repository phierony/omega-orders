import Mathlib
import FHW.DecodingDef

/-!
# The construction (Chapter 9 of the blueprint)

Throughout, `h : Hyp S U D prec g`, and `ι` is a finite type indexing the coordinates. A
*target* is a tuple `t : ι → ℝ` with `t i ∈ D` for all `i`.
-/

namespace FHW

open Set

/-- A state `(d, y, α, β, κ, μ)` with `d, y ∈ ℝ` and `α, β, κ, μ ∈ ℝ^ι`
(Definition `def:state`). -/
structure State (ι : Type) where
  /-- The current stage. -/
  d : ℝ
  /-- The right end of the current interval `(d, y)` for the stage real. -/
  y : ℝ
  /-- The left neighbours of the coding reals at stage `d`. -/
  α : ι → ℝ
  /-- The right neighbours of the coding reals at stage `d`. -/
  β : ι → ℝ
  /-- The left ends of the current intervals for the coding reals. -/
  κ : ι → ℝ
  /-- The right ends of the current intervals for the coding reals. -/
  μ : ι → ℝ

variable {S : DefStructure} {U D : Set ℝ} {prec : ℝ → ℝ → Prop} {g : ℝ → ℝ → ℝ → ℝ → ℝ}

/-- If `F ∩ I = ∅`, no element of `F` lies in `I`. -/
theorem not_mem_of_inter_eq_empty {F I : Set ℝ} (h : F ∩ I = ∅) {e : ℝ} (he : e ∈ F) :
    e ∉ I := by
  intro he'
  have hFI : e ∈ F ∩ I := ⟨he, he'⟩
  rw [h] at hFI
  exact hFI

namespace Hyp

/-- `Good(t, s)`: the state `s` is good for the target `t` (Definition `def:good`). -/
structure Good (U D : Set ℝ) (prec : ℝ → ℝ → Prop) (g : ℝ → ℝ → ℝ → ℝ → ℝ) {ι : Type}
    (t : ι → ℝ) (s : State ι) : Prop where
  /-- (G1) -/
  d_mem_D : s.d ∈ D
  /-- (G1) -/
  d_mem_U : s.d ∈ U
  /-- (G1) -/
  preceq_d : ∀ i, Preceq D prec (t i) s.d
  /-- (G2) -/
  d_lt_y : s.d < s.y
  /-- (G2) -/
  Ioo_d_y_subset : Ioo s.d s.y ⊆ U
  /-- (G2) No element of `D_{⪯ d}` lies in `(d, y)`. -/
  gap_d_y : ∀ e ∈ initSeg D prec s.d, e ∉ Ioo s.d s.y
  /-- (G3) -/
  α_preceq : ∀ i, Preceq D prec (s.α i) s.d
  /-- (G3) -/
  β_preceq : ∀ i, Preceq D prec (s.β i) s.d
  /-- (G3) -/
  α_mem_U : ∀ i, s.α i ∈ U
  /-- (G3) -/
  β_mem_U : ∀ i, s.β i ∈ U
  /-- (G3) -/
  α_lt_β : ∀ i, s.α i < s.β i
  /-- (G3) No element of `D_{⪯ d}` lies in `(α i, β i)`. -/
  gap_α_β : ∀ i, ∀ e ∈ initSeg D prec s.d, e ∉ Ioo (s.α i) (s.β i)
  /-- (G4) -/
  α_le_κ : ∀ i, s.α i ≤ s.κ i
  /-- (G4) -/
  κ_lt_μ : ∀ i, s.κ i < s.μ i
  /-- (G4) -/
  μ_le_β : ∀ i, s.μ i ≤ s.β i
  /-- (G4) On `(κ i, μ i)`, `g` decodes to the target. -/
  g_eq : ∀ i, ∀ c ∈ Ioo (s.κ i) (s.μ i), g c (s.α i) (s.β i) s.d = t i

/-- `Next(s, s')`: `s'` is a successor state of `s` (Definition `def:next`). -/
structure Next (D : Set ℝ) (prec : ℝ → ℝ → Prop) {ι : Type} (s s' : State ι) : Prop where
  /-- (N1) -/
  prec_d : prec s.d s'.d
  /-- (N2) -/
  d_lt_d : s.d < s'.d
  /-- (N2) -/
  y_lt_y : s'.y < s.y
  /-- (N3) No stage strictly between `d` and `d'` is a left approximation of `c ∈ (d', y')`. -/
  not_mem_leftApprox : ∀ c ∈ Ioo s'.d s'.y, ∀ e, prec s.d e → prec e s'.d →
    e ∉ leftApprox D prec c
  /-- (N4) -/
  κ_lt_α : ∀ i, s.κ i < s'.α i
  /-- (N4) -/
  β_lt_μ : ∀ i, s'.β i < s.μ i

/-- Lemma `lem:init`. -/
theorem exists_good (h : Hyp S U D prec g) {ι : Type} [Finite ι] (t : ι → ℝ)
    (ht : ∀ i, t i ∈ D) : ∃ s : State ι, Good U D prec g t s := by
  have hω := h.omega
  -- step 1: `u < v` with `[u, v] ⊆ U`, and `x < x'` in `D ∩ (u, v)`
  obtain ⟨u, v, huv, hUuv⟩ := h.exists_Icc_subset_U
  have hIoo : Ioo u v ⊆ U := Ioo_subset_Icc_self.trans hUuv
  obtain ⟨x, x', hxx', hx, hx'⟩ := h.exists_two_mem_D_Ioo huv hIoo
  -- step 2: a `⪯`-greatest element `b` of `{x, x'} ∪ {t i}`
  have hFD : {x, x'} ∪ range t ⊆ D :=
    union_subset (insert_subset hx.1 (singleton_subset_iff.2 hx'.1)) (range_subset_iff.2 ht)
  obtain ⟨b, hbF, hbmax⟩ := hω.exists_max hFD ((Set.toFinite {x, x'}).union (finite_range t))
    ⟨x, mem_union_left _ (mem_insert x _)⟩
  -- step 3: `d ∈ D ∩ (u, v)` with `b ≺ d`
  obtain ⟨d, ⟨hdD, hd⟩, hbd⟩ := h.exists_mem_D_Ioo_prec huv hIoo (hFD hbF)
  have hFd : ∀ z ∈ {x, x'} ∪ range t, Preceq D prec z d := fun z hz ↦
    Or.inl (hω.prec_of_preceq_of_prec (hbmax z hz) hbd)
  have htd : ∀ i, Preceq D prec (t i) d := fun i ↦ hFd _ (mem_union_right _ (mem_range_self i))
  have hxd : Preceq D prec x d := hFd _ (mem_union_left _ (mem_insert x _))
  have hx'd : Preceq D prec x' d :=
    hFd _ (mem_union_left _ (mem_insert_of_mem x (mem_singleton x')))
  -- step 4: the interval `(d, y)` for the stage real
  obtain ⟨tstar, hdt, hUt⟩ := exists_Icc_subset_of_isOpen h.isOpen_U (hIoo hd)
  obtain ⟨y, hdy, hyt, hgap⟩ := exists_gap (hω.initSeg_finite d) hdt
  -- step 5: `x < xb` consecutive in `D_{⪯ d}`
  obtain ⟨xb, hxbF, hxxb, hxbx', hgapxb⟩ :=
    exists_consecutive (hω.initSeg_finite d) hx'd hxx'
  have hxbU : xb ∈ U := hIoo ⟨hx.2.1.trans hxxb, hxbx'.trans_lt hx'.2.2⟩
  -- step 6: coding intervals
  have hcod : ∀ i, ∃ κ μ, κ < μ ∧ x ≤ κ ∧ μ ≤ xb ∧ ∀ c ∈ Ioo κ μ, g c x xb d = t i :=
    fun i ↦ h.exists_coding_interval (hIoo hx.2) hxbU hxxb (htd i)
  choose κ μ hκμ hxκ hμxb hgκμ using hcod
  exact ⟨⟨d, y, fun _ ↦ x, fun _ ↦ xb, κ, μ⟩,
    { d_mem_D := hdD
      d_mem_U := hIoo hd
      preceq_d := htd
      d_lt_y := hdy
      Ioo_d_y_subset := (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hyt)).trans hUt
      gap_d_y := fun e he ↦ not_mem_of_inter_eq_empty hgap he
      α_preceq := fun _ ↦ hxd
      β_preceq := fun _ ↦ hxbF
      α_mem_U := fun _ ↦ hIoo hx.2
      β_mem_U := fun _ ↦ hxbU
      α_lt_β := fun _ ↦ hxxb
      gap_α_β := fun _ e he ↦ not_mem_of_inter_eq_empty hgapxb he
      α_le_κ := hxκ
      κ_lt_μ := hκμ
      μ_le_β := hμxb
      g_eq := hgκμ }⟩

end Hyp

/-- Lemma `lem:key`: one new left approximation. -/
theorem not_mem_leftApprox_of_isMin (hω : IsOmegaOrder D prec) {d w d' y' : ℝ}
    (hd' : d' ∈ D ∩ Ioo d w) (hmin : ∀ e ∈ D ∩ Ioo d w, Preceq D prec d' e)
    (hy' : y' ≤ w) : ∀ c ∈ Ioo d' y', ∀ e, prec d e → prec e d' → e ∉ leftApprox D prec c := by
  intro c hc e hde hed'
  have heD : e ∈ D := (hω.mem_of_prec hde).2
  -- `e ∉ (d, w)`, since otherwise `d' ⪯ e`
  have hnot : e ∉ Ioo d w := fun he ↦ hω.not_prec_of_preceq (hmin e ⟨heD, he⟩) hed'
  have hne : e ≠ d := by
    rintro rfl
    exact hω.irrefl e hde
  rcases lt_or_ge e d with hed | hde'
  · exact not_mem_leftApprox_of_lt hde hed (hd'.2.1.trans hc.1)
  · have hwe : w ≤ e := by
      by_contra hwe
      exact hnot ⟨lt_of_le_of_ne hde' hne.symm, not_le.1 hwe⟩
    exact not_mem_leftApprox_of_le (hc.2.le.trans (hy'.trans hwe))

namespace Hyp

/-- Lemma `lem:step`. -/
theorem exists_good_next (h : Hyp S U D prec g) {ι : Type} [Finite ι] {t t' : ι → ℝ}
    (ht' : ∀ i, t' i ∈ D) {s : State ι} (hs : Good U D prec g t s) :
    ∃ s' : State ι, Good U D prec g t' s' ∧ Next D prec s s' := by
  have hω := h.omega
  -- step 1: `x i < x' i` in `D ∩ (κ i, μ i)`
  have hsub : ∀ i, Ioo (s.κ i) (s.μ i) ⊆ U := fun i ↦
    Ioo_subset_Icc_self.trans ((Icc_subset_Icc (hs.α_le_κ i) (hs.μ_le_β i)).trans
      (h.Icc_subset_U (hs.α_mem_U i) (hs.β_mem_U i)))
  have hx : ∀ i, ∃ x x', x < x' ∧ x ∈ D ∩ Ioo (s.κ i) (s.μ i) ∧ x' ∈ D ∩ Ioo (s.κ i) (s.μ i) :=
    fun i ↦ h.exists_two_mem_D_Ioo (hs.κ_lt_μ i) (hsub i)
  choose x x' hxx' hx hx' using hx
  -- step 2: a `⪯`-greatest element `b` of `{d} ∪ {t' i, x i, x' i}`
  have hFD : insert s.d (range t' ∪ range x ∪ range x') ⊆ D :=
    insert_subset hs.d_mem_D (union_subset (union_subset (range_subset_iff.2 ht')
      (range_subset_iff.2 fun i ↦ (hx i).1)) (range_subset_iff.2 fun i ↦ (hx' i).1))
  obtain ⟨b, hbF, hbmax⟩ := hω.exists_max hFD
    ((((finite_range t').union (finite_range x)).union (finite_range x')).insert s.d)
    ⟨s.d, mem_insert _ _⟩
  have hbD : b ∈ D := hFD hbF
  have hdb : Preceq D prec s.d b := hbmax _ (mem_insert _ _)
  have ht'b : ∀ i, Preceq D prec (t' i) b := fun i ↦
    hbmax _ (mem_insert_of_mem _ (mem_union_left _ (mem_union_left _ (mem_range_self i))))
  have hxb : ∀ i, Preceq D prec (x i) b := fun i ↦
    hbmax _ (mem_insert_of_mem _ (mem_union_left _ (mem_union_right _ (mem_range_self i))))
  have hx'b : ∀ i, Preceq D prec (x' i) b := fun i ↦
    hbmax _ (mem_insert_of_mem _ (mem_union_right _ (mem_range_self i)))
  -- step 3: `w` with `d < w ≤ y` and no element of `D_{⪯ b}` in `(d, w)`
  obtain ⟨w, hdw, hwy, hgapw⟩ := exists_gap (hω.initSeg_finite b) hs.d_lt_y
  -- step 4: the new stage `d'`, the `⪯`-least element of `D ∩ (d, w)`
  have hUw : Ioo s.d w ⊆ U := (Ioo_subset_Ioo_right hwy).trans hs.Ioo_d_y_subset
  obtain ⟨d', hd', hmin⟩ := h.exists_min_mem_D_Ioo hdw hUw
  have hbd' : prec b d' := hω.lt_of_not_preceq hd'.1 hbD fun hd'b ↦
    not_mem_of_inter_eq_empty hgapw hd'b hd'.2
  have hdd' : prec s.d d' := hω.prec_of_preceq_of_prec hdb hbd'
  have ht'd' : ∀ i, prec (t' i) d' := fun i ↦ hω.prec_of_preceq_of_prec (ht'b i) hbd'
  have hxd' : ∀ i, prec (x i) d' := fun i ↦ hω.prec_of_preceq_of_prec (hxb i) hbd'
  have hx'd' : ∀ i, prec (x' i) d' := fun i ↦ hω.prec_of_preceq_of_prec (hx'b i) hbd'
  -- step 5: `z` with `d' < z ≤ w` and no element of `D_{⪯ d'}` in `(d', z)`
  obtain ⟨z, hd'z, hzw, hgapz⟩ := exists_gap (hω.initSeg_finite d') hd'.2.2
  -- step 6: `x i < β' i` consecutive in `D_{⪯ d'}`
  have hβ' : ∀ i, ∃ β ∈ initSeg D prec d', x i < β ∧ β ≤ x' i ∧
      initSeg D prec d' ∩ Ioo (x i) β = ∅ := fun i ↦
    exists_consecutive (hω.initSeg_finite d') (Or.inl (hx'd' i)) (hxx' i)
  choose β' hβ'F hxβ' hβ'x' hgapβ' using hβ'
  have hβ'U : ∀ i, β' i ∈ U := fun i ↦
    hsub i ⟨(hx i).2.1.trans (hxβ' i), (hβ'x' i).trans_lt (hx' i).2.2⟩
  -- step 7: coding intervals
  have hcod : ∀ i, ∃ κ μ, κ < μ ∧ x i ≤ κ ∧ μ ≤ β' i ∧
      ∀ c ∈ Ioo κ μ, g c (x i) (β' i) d' = t' i := fun i ↦
    h.exists_coding_interval (hsub i (hx i).2) (hβ'U i) (hxβ' i) (Or.inl (ht'd' i))
  choose κ' μ' hκμ' hxκ' hμβ' hg' using hcod
  -- the new right end `y' = (d' + z) / 2`
  have hy'1 : d' < (d' + z) / 2 := by linarith
  have hy'2 : (d' + z) / 2 < z := by linarith
  have hy'3 : (d' + z) / 2 ≤ s.y := by linarith
  have hy'4 : (d' + z) / 2 < s.y := by linarith
  have hy'w : (d' + z) / 2 ≤ w := by linarith
  refine ⟨⟨d', (d' + z) / 2, x, β', κ', μ'⟩, ?_, ?_⟩
  · exact
      { d_mem_D := hd'.1
        d_mem_U := hUw hd'.2
        preceq_d := fun i ↦ Or.inl (ht'd' i)
        d_lt_y := hy'1
        Ioo_d_y_subset := (Ioo_subset_Ioo hd'.2.1.le hy'3).trans hs.Ioo_d_y_subset
        gap_d_y := fun e he he' ↦ not_mem_of_inter_eq_empty hgapz he ⟨he'.1, he'.2.trans hy'2⟩
        α_preceq := fun i ↦ Or.inl (hxd' i)
        β_preceq := hβ'F
        α_mem_U := fun i ↦ hsub i (hx i).2
        β_mem_U := hβ'U
        α_lt_β := hxβ'
        gap_α_β := fun i e he ↦ not_mem_of_inter_eq_empty (hgapβ' i) he
        α_le_κ := hxκ'
        κ_lt_μ := hκμ'
        μ_le_β := hμβ'
        g_eq := hg' }
  · exact
      { prec_d := hdd'
        d_lt_d := hd'.2.1
        y_lt_y := hy'4
        not_mem_leftApprox := not_mem_leftApprox_of_isMin hω hd' hmin hy'w
        κ_lt_α := fun i ↦ (hx i).2.1
        β_lt_μ := fun i ↦ (hβ'x' i).trans_lt (hx' i).2.2 }

/-- Lemma `lem:seq`. -/
theorem exists_good_seq (h : Hyp S U D prec g) {ι : Type} [Finite ι] (a : ℕ → ι → ℝ)
    (ha : ∀ n i, a n i ∈ D) :
    ∃ s : ℕ → State ι, ∀ n, Good U D prec g (a n) (s n) ∧ Next D prec (s n) (s (n + 1)) := by
  obtain ⟨s₀, hs₀⟩ := h.exists_good (a 0) (ha 0)
  have : Nonempty (State ι) := ⟨s₀⟩
  have hex : ∀ n (s : State ι), Good U D prec g (a n) s →
      ∃ s' : State ι, Good U D prec g (a (n + 1)) s' ∧ Next D prec s s' :=
    fun n _ hs ↦ h.exists_good_next (ha (n + 1)) hs
  choose! next hnext using hex
  -- the sequence `s₀, next 0 s₀, next 1 (next 0 s₀), …`
  have hgood : ∀ n, Good U D prec g (a n) (Nat.rec s₀ (fun n s ↦ next n s) n : State ι) := by
    intro n
    induction n with
    | zero => exact hs₀
    | succ n ih => exact (hnext n _ ih).1
  exact ⟨fun n ↦ (Nat.rec s₀ (fun n s ↦ next n s) n : State ι),
    fun n ↦ ⟨hgood n, (hnext n _ (hgood n)).2⟩⟩

/-- Lemma `lem:limits`. -/
theorem exists_limits {ι : Type} {a : ℕ → ι → ℝ} {s : ℕ → State ι}
    (hs : ∀ n, Good U D prec g (a n) (s n) ∧ Next D prec (s n) (s (n + 1))) :
    ∃ (γ : ℝ) (c : ι → ℝ), ∀ n, (s n).d < γ ∧ γ < (s n).y ∧
      ∀ i, (s n).κ i < c i ∧ c i < (s n).μ i := by
  obtain ⟨γ, hγ⟩ := exists_forall_mem_Ioo (p := fun n ↦ (s n).d) (q := fun n ↦ (s n).y)
    (strictMono_nat_of_lt_succ fun n ↦ (hs n).2.d_lt_d)
    (strictAnti_nat_of_succ_lt fun n ↦ (hs n).2.y_lt_y) fun n ↦ (hs n).1.d_lt_y
  have hc : ∀ i, ∃ c, ∀ n, (s n).κ i < c ∧ c < (s n).μ i := fun i ↦
    exists_forall_mem_Ioo (p := fun n ↦ (s n).κ i) (q := fun n ↦ (s n).μ i)
      (strictMono_nat_of_lt_succ fun n ↦ ((hs n).2.κ_lt_α i).trans_le ((hs (n + 1)).1.α_le_κ i))
      (strictAnti_nat_of_succ_lt fun n ↦ ((hs (n + 1)).1.μ_le_β i).trans_lt ((hs n).2.β_lt_μ i))
      fun n ↦ (hs n).1.κ_lt_μ i
  choose c hc using hc
  exact ⟨γ, c, fun n ↦ ⟨(hγ n).1, (hγ n).2, fun i ↦ hc i n⟩⟩

/-- Lemma `lem:stages`: the stages are the left approximations of `γ` above `d₀`. -/
theorem leftApprox_eq_range (h : Hyp S U D prec g) {ι : Type} {a : ℕ → ι → ℝ}
    {s : ℕ → State ι} (hs : ∀ n, Good U D prec g (a n) (s n) ∧ Next D prec (s n) (s (n + 1)))
    {γ : ℝ} (hγ : ∀ n, (s n).d < γ ∧ γ < (s n).y) :
    {e | e ∈ leftApprox D prec γ ∧ Preceq D prec (s 0).d e} = range fun n ↦ (s n).d := by
  have hω := h.omega
  have hd : ∀ n, prec (s n).d (s (n + 1)).d := fun n ↦ (hs n).2.prec_d
  ext e
  constructor
  · rintro ⟨he, h0e⟩
    rcases h0e with h0e | ⟨rfl, -⟩
    · obtain ⟨n, hne, hen⟩ := hω.exists_bracket hd h0e
      rcases hen with hen | ⟨rfl, -⟩
      · exact absurd he ((hs n).2.not_mem_leftApprox γ (hγ (n + 1)) e hne hen)
      · exact ⟨n + 1, rfl⟩
    · exact ⟨0, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨mem_leftApprox_of_gap (hs n).1.d_mem_D (hγ n) (hs n).1.gap_d_y,
      hω.preceq_of_le hd (Nat.zero_le n)⟩

/-- Lemma `lem:decode-stages`. -/
theorem decodes_stage {ι : Type} {a : ℕ → ι → ℝ} {s : ℕ → State ι}
    (hs : ∀ n, Good U D prec g (a n) (s n) ∧ Next D prec (s n) (s (n + 1))) {c : ι → ℝ}
    (hc : ∀ n i, (s n).κ i < c i ∧ c i < (s n).μ i) (n : ℕ) (i : ι) :
    Decodes D prec g (c i) (s n).d (a n i) := by
  have hG := (hs n).1
  have hαc : (s n).α i < c i := (hG.α_le_κ i).trans_lt (hc n i).1
  have hcβ : c i < (s n).β i := (hc n i).2.trans_le (hG.μ_le_β i)
  have hgap : ∀ y, Preceq D prec y (s n).d → y ∉ Ioo ((s n).α i) ((s n).β i) :=
    fun y hy ↦ hG.gap_α_β i y hy
  exact ⟨(s n).α i, (s n).β i,
    isLeftNbr_of_gap hG.d_mem_D (hG.α_preceq i) hαc hcβ hgap,
    isRightNbr_of_gap hG.d_mem_D (hG.β_preceq i) hαc hcβ hgap,
    (hG.g_eq i (c i) (hc n i)).symm⟩

/-- Theorem `thm:coding`: every nonempty `A ⊆ D^ι` is a coded set. -/
theorem exists_codedSet_eq (h : Hyp S U D prec g) {ι : Type} [Finite ι] {A : Set (ι → ℝ)}
    (hne : A.Nonempty) (hA : A ⊆ univ.pi fun _ ↦ D) :
    ∃ (δ γ : ℝ) (c : ι → ℝ), codedSet D prec g δ γ c = A := by
  -- `A` is countable, so `A = {a n | n ∈ ℕ}`
  have hsub : A ⊆ {f : ι → ℝ | ∀ i, f i ∈ D} := fun f hf i ↦ hA hf i (mem_univ i)
  have hAc : A.Countable := (Set.countable_pi fun _ ↦ h.omega.countable).mono hsub
  obtain ⟨a, rfl⟩ := hAc.exists_eq_range hne
  have ha : ∀ n i, a n i ∈ D := fun n i ↦ hA (mem_range_self n) i (mem_univ i)
  obtain ⟨s, hs⟩ := h.exists_good_seq a ha
  obtain ⟨γ, c, hγc⟩ := exists_limits hs
  have hstages := h.leftApprox_eq_range hs fun n ↦ ⟨(hγc n).1, (hγc n).2.1⟩
  have hdec := decodes_stage hs fun n i ↦ (hγc n).2.2 i
  refine ⟨(s 0).d, γ, c, ?_⟩
  ext x
  constructor
  · rintro ⟨e, he, h0e, hx⟩
    have he' : e ∈ {e | e ∈ leftApprox D prec γ ∧ Preceq D prec (s 0).d e} := ⟨he, h0e⟩
    rw [hstages] at he'
    obtain ⟨n, rfl⟩ := he'
    exact ⟨n, funext fun i ↦ ((hx i).unique (hdec n i)).symm⟩
  · rintro ⟨n, rfl⟩
    have hn : (s n).d ∈ {e | e ∈ leftApprox D prec γ ∧ Preceq D prec (s 0).d e} := by
      rw [hstages]
      exact ⟨n, rfl⟩
    exact ⟨(s n).d, hn.1, hn.2, hdec n⟩

end Hyp

end FHW
