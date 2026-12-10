import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Nat

/-!
# Facts about ω-orders

Blueprint chapter `chap:omega` (`blueprint/src/chapters/omega-orders.tex`).
-/

namespace FHW

open Set

/-- `Preceq D prec x y` is `x ⪯ y`: `x ≺ y`, or `x = y ∈ D` (Definition `def:omega`). -/
def Preceq (D : Set ℝ) (prec : ℝ → ℝ → Prop) (x y : ℝ) : Prop :=
  prec x y ∨ (x = y ∧ y ∈ D)

/-- `prec` is an *ω-order on `D`* (Definition `def:omega`). -/
structure IsOmegaOrder (D : Set ℝ) (prec : ℝ → ℝ → Prop) : Prop where
  /-- (O1) `x ≺ y` implies `x ∈ D` and `y ∈ D`. -/
  mem_of_prec : ∀ {x y : ℝ}, prec x y → x ∈ D ∧ y ∈ D
  /-- (O2) A map `ν : ℝ → ℕ`, bijective from `D` onto `ℕ`, with `x ≺ y ↔ ν x < ν y` on `D`. -/
  exists_rank : ∃ ν : ℝ → ℕ, BijOn ν D univ ∧ ∀ x ∈ D, ∀ y ∈ D, (prec x y ↔ ν x < ν y)

/-- A map `ν` as in (O2), fixed by choice. -/
noncomputable def IsOmegaOrder.rank {D : Set ℝ} {prec : ℝ → ℝ → Prop}
    (h : IsOmegaOrder D prec) : ℝ → ℕ :=
  h.exists_rank.choose

variable {D : Set ℝ} {prec : ℝ → ℝ → Prop}

/-- The initial segment `D_{⪯ d} = {e | e ⪯ d}` (Definition `def:initseg`). -/
def initSeg (D : Set ℝ) (prec : ℝ → ℝ → Prop) (d : ℝ) : Set ℝ :=
  {e | Preceq D prec e d}

namespace IsOmegaOrder

/-! ### The rank map -/

theorem rank_bijOn (h : IsOmegaOrder D prec) : BijOn h.rank D univ :=
  h.exists_rank.choose_spec.1

theorem rank_injOn (h : IsOmegaOrder D prec) : InjOn h.rank D :=
  h.rank_bijOn.injOn

theorem prec_iff_rank_lt (h : IsOmegaOrder D prec) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    prec x y ↔ h.rank x < h.rank y :=
  h.exists_rank.choose_spec.2 x hx y hy

/-! ### Lemma `lem:omega-basic` -/

theorem preceq_iff (h : IsOmegaOrder D prec) {x y : ℝ} :
    Preceq D prec x y ↔ x ∈ D ∧ y ∈ D ∧ h.rank x ≤ h.rank y := by
  constructor
  · rintro (hxy | ⟨rfl, hy⟩)
    · obtain ⟨hx, hy⟩ := h.mem_of_prec hxy
      exact ⟨hx, hy, ((h.prec_iff_rank_lt hx hy).1 hxy).le⟩
    · exact ⟨hy, hy, le_rfl⟩
  · rintro ⟨hx, hy, hle⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl ((h.prec_iff_rank_lt hx hy).2 hlt)
    · exact Or.inr ⟨h.rank_injOn hx hy heq, hy⟩

protected theorem irrefl (h : IsOmegaOrder D prec) (x : ℝ) : ¬prec x x := fun hxx ↦
  lt_irrefl _ ((h.prec_iff_rank_lt (h.mem_of_prec hxx).1 (h.mem_of_prec hxx).1).1 hxx)

protected theorem trans (h : IsOmegaOrder D prec) {x y z : ℝ} (hxy : prec x y)
    (hyz : prec y z) : prec x z := by
  obtain ⟨hx, hy⟩ := h.mem_of_prec hxy
  obtain ⟨-, hz⟩ := h.mem_of_prec hyz
  exact (h.prec_iff_rank_lt hx hz).2
    (((h.prec_iff_rank_lt hx hy).1 hxy).trans ((h.prec_iff_rank_lt hy hz).1 hyz))

theorem preceq_trans (h : IsOmegaOrder D prec) {x y z : ℝ} (hxy : Preceq D prec x y)
    (hyz : Preceq D prec y z) : Preceq D prec x z := by
  obtain ⟨hx, -, h1⟩ := h.preceq_iff.1 hxy
  obtain ⟨-, hz, h2⟩ := h.preceq_iff.1 hyz
  exact h.preceq_iff.2 ⟨hx, hz, h1.trans h2⟩

theorem prec_of_preceq_of_prec (h : IsOmegaOrder D prec) {x y z : ℝ} (hxy : Preceq D prec x y)
    (hyz : prec y z) : prec x z := by
  obtain ⟨hx, hy, h1⟩ := h.preceq_iff.1 hxy
  obtain ⟨-, hz⟩ := h.mem_of_prec hyz
  exact (h.prec_iff_rank_lt hx hz).2 (h1.trans_lt ((h.prec_iff_rank_lt hy hz).1 hyz))

theorem lt_of_not_preceq (h : IsOmegaOrder D prec) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D)
    (hxy : ¬Preceq D prec x y) : prec y x :=
  (h.prec_iff_rank_lt hy hx).2 (not_le.1 fun hle ↦ hxy (h.preceq_iff.2 ⟨hx, hy, hle⟩))

theorem not_prec_of_preceq (h : IsOmegaOrder D prec) {x y : ℝ} (hxy : Preceq D prec x y) :
    ¬prec y x := by
  intro hyx
  obtain ⟨hx, hy, hle⟩ := h.preceq_iff.1 hxy
  exact absurd ((h.prec_iff_rank_lt hy hx).1 hyx) (not_lt.2 hle)

/-! ### Finiteness, least and greatest elements -/

/-- Lemma `lem:initseg-finite`. -/
theorem initSeg_finite (h : IsOmegaOrder D prec) (d : ℝ) : (initSeg D prec d).Finite := by
  have hmaps : MapsTo h.rank (initSeg D prec d) (Iic (h.rank d)) := fun e he ↦
    (h.preceq_iff.1 he).2.2
  have hinj : InjOn h.rank (initSeg D prec d) := h.rank_injOn.mono fun e he ↦
    (h.preceq_iff.1 he).1
  exact Set.Finite.of_finite_image ((Set.finite_Iic _).subset hmaps.image_subset) hinj

/-- Lemma `lem:omega-min`. -/
theorem exists_min (h : IsOmegaOrder D prec) {X : Set ℝ} (hXD : X ⊆ D) (hX : X.Nonempty) :
    ∃ x₀ ∈ X, ∀ x ∈ X, Preceq D prec x₀ x := by
  classical
  have hex : ∃ k, ∃ x ∈ X, h.rank x = k := ⟨_, hX.some, hX.some_mem, rfl⟩
  obtain ⟨x₀, hx₀, hk⟩ := Nat.find_spec hex
  refine ⟨x₀, hx₀, fun x hx ↦ h.preceq_iff.2 ⟨hXD hx₀, hXD hx, ?_⟩⟩
  rw [hk]
  exact Nat.find_min' hex ⟨x, hx, rfl⟩

/-- Lemma `lem:omega-max`. -/
theorem exists_max (h : IsOmegaOrder D prec) {F : Set ℝ} (hFD : F ⊆ D) (hF : F.Finite)
    (hne : F.Nonempty) : ∃ b ∈ F, ∀ x ∈ F, Preceq D prec x b := by
  obtain ⟨b, hb, hmax⟩ := Set.exists_max_image F h.rank hF hne
  exact ⟨b, hb, fun x hx ↦ h.preceq_iff.2 ⟨hFD hx, hFD hb, hmax x hx⟩⟩

/-- Lemma `lem:omega-countable`. -/
protected theorem countable (h : IsOmegaOrder D prec) : D.Countable :=
  (mapsTo_univ h.rank D).countable_of_injOn h.rank_injOn countable_univ

/-! ### Increasing sequences -/

/-- Lemma `lem:omega-mono` (1). -/
theorem preceq_of_le (h : IsOmegaOrder D prec) {d : ℕ → ℝ} (hd : ∀ n, prec (d n) (d (n + 1)))
    {k n : ℕ} (hkn : k ≤ n) : Preceq D prec (d k) (d n) := by
  induction n, hkn using Nat.le_induction with
  | base => exact Or.inr ⟨rfl, (h.mem_of_prec (hd k)).1⟩
  | succ n _ ih => exact h.preceq_trans ih (Or.inl (hd n))

/-- Lemma `lem:omega-mono` (2). -/
theorem exists_preceq (h : IsOmegaOrder D prec) {d : ℕ → ℝ} (hd : ∀ n, prec (d n) (d (n + 1)))
    {e : ℝ} (he : e ∈ D) : ∃ n, Preceq D prec e (d n) := by
  have hmono : StrictMono fun n ↦ h.rank (d n) := strictMono_nat_of_lt_succ fun n ↦
    (h.prec_iff_rank_lt (h.mem_of_prec (hd n)).1 (h.mem_of_prec (hd n)).2).1 (hd n)
  exact ⟨h.rank e, h.preceq_iff.2 ⟨he, (h.mem_of_prec (hd _)).1, hmono.id_le (h.rank e)⟩⟩

/-- Lemma `lem:omega-bracket`. -/
theorem exists_bracket (h : IsOmegaOrder D prec) {d : ℕ → ℝ}
    (hd : ∀ n, prec (d n) (d (n + 1))) {e : ℝ} (he : prec (d 0) e) :
    ∃ n, prec (d n) e ∧ Preceq D prec e (d (n + 1)) := by
  classical
  have heD := (h.mem_of_prec he).2
  have hex : ∃ k, Preceq D prec e (d k) := h.exists_preceq hd heD
  have hk : Nat.find hex ≠ 0 := by
    intro h0
    have h1 := Nat.find_spec hex
    rw [h0] at h1
    exact h.not_prec_of_preceq h1 he
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  refine ⟨n, h.lt_of_not_preceq heD (h.mem_of_prec (hd n)).1 (Nat.find_min hex (by omega)), ?_⟩
  have h2 := Nat.find_spec hex
  rwa [hn] at h2

end IsOmegaOrder

/-! ### Constructing ω-orders -/

/-- Lemma `lem:omega-of-iso`: if `(D, ⊲)` has order type `ω`, the restriction of `⊲` to `D` is
an ω-order on `D`, and its `⪯` is "`⊲` or `=`" on `D`. -/
theorem isOmegaOrder_restrict {D : Set ℝ} {lhd : ℝ → ℝ → Prop}
    (hμ : ∃ μ : ℝ → ℕ, BijOn μ D univ ∧ ∀ x ∈ D, ∀ y ∈ D, (lhd x y ↔ μ x < μ y)) :
    IsOmegaOrder D (fun x y ↦ x ∈ D ∧ y ∈ D ∧ lhd x y) ∧
      ∀ x ∈ D, ∀ y ∈ D,
        (Preceq D (fun x y ↦ x ∈ D ∧ y ∈ D ∧ lhd x y) x y ↔ lhd x y ∨ x = y) := by
  obtain ⟨μ, hbij, hμ⟩ := hμ
  refine ⟨⟨fun hxy ↦ ⟨hxy.1, hxy.2.1⟩, μ, hbij, fun x hx y hy ↦ ?_⟩, fun x hx y hy ↦ ?_⟩
  · simpa [hx, hy] using hμ x hx y hy
  · simp [Preceq, hx, hy]

/-- Lemma `lem:omega-of-finite`: a strict total order on an infinite set `E` whose initial
segments are finite is an ω-order on `E`. -/
theorem isOmegaOrder_of_finite_initSeg {E : Set ℝ} {prec : ℝ → ℝ → Prop} (hE : E.Infinite)
    (hmem : ∀ x y, prec x y → x ∈ E ∧ y ∈ E) (hirr : ∀ x, ¬prec x x)
    (htrans : ∀ x y z, prec x y → prec y z → prec x z)
    (htot : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → prec e e' ∨ prec e' e)
    (hfin : ∀ e ∈ E, {e' | prec e' e}.Finite) : IsOmegaOrder E prec := by
  -- `ν x` is the number of predecessors of `x`
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ → ℕ, ∀ x, ν x = {e' | prec e' x}.ncard := ⟨_, fun _ ↦ rfl⟩
  -- (1) `ν` is strictly monotone
  have hlt : ∀ e e', prec e e' → ν e < ν e' := by
    intro e e' hee'
    rw [hν, hν]
    exact Set.ncard_lt_ncard ⟨fun x hx ↦ htrans x e e' hx hee', fun hsub ↦ hirr e (hsub hee')⟩
      (hfin e' (hmem e e' hee').2)
  -- (2) `≺` is `<` of ranks on `E`
  have hiff : ∀ e ∈ E, ∀ e' ∈ E, (prec e e' ↔ ν e < ν e') := by
    intro e he e' he'
    refine ⟨hlt e e', fun hν' ↦ ?_⟩
    by_contra hne
    rcases eq_or_ne e e' with rfl | hne'
    · exact lt_irrefl _ hν'
    · rcases htot e he e' he' hne' with h1 | h1
      · exact hne h1
      · exact lt_asymm hν' (hlt e' e h1)
  have hinj : InjOn ν E := by
    intro e he e' he' heq
    by_contra hne
    rcases htot e he e' he' hne with h1 | h1
    · exact (hlt e e' h1).ne heq
    · exact (hlt e' e h1).ne heq.symm
  -- (3) `ν(E)` is downward closed
  have hdown : ∀ e ∈ E, ∀ j < ν e, ∃ e' ∈ E, ν e' = j := by
    intro e he j hj
    have hmaps : MapsTo ν {e' | prec e' e} (Iio (ν e)) := fun e' he' ↦ hlt e' e he'
    have hinjP : InjOn ν {e' | prec e' e} := hinj.mono fun e' he' ↦ (hmem e' e he').1
    have h1 : (ν '' {e' | prec e' e}).ncard = ν e := by
      rw [hinjP.ncard_image, hν]
    have h2 : (Iio (ν e)).ncard = ν e := by
      rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    have heq : ν '' {e' | prec e' e} = Iio (ν e) :=
      Set.eq_of_subset_of_ncard_le hmaps.image_subset (h2.trans h1.symm).le (Set.finite_Iio _)
    have hj' : j ∈ ν '' {e' | prec e' e} := by
      rw [heq]
      exact hj
    obtain ⟨e', he', rfl⟩ := hj'
    exact ⟨e', (hmem e' e he').1, rfl⟩
  -- (4) so `ν` maps `E` onto `ℕ`
  have hsurj : SurjOn ν E univ := by
    intro k _
    obtain ⟨m, ⟨e, he, rfl⟩, hkm⟩ := ((Set.infinite_image_iff hinj).2 hE).exists_gt k
    exact hdown e he k hkm
  exact ⟨fun hxy ↦ hmem _ _ hxy, ν, ⟨fun x _ ↦ mem_univ _, hinj, hsurj⟩, hiff⟩

end FHW
