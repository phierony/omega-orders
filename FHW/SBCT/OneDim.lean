import FHW.Analysis.Gaps
import FHW.Definability.DenseOmega
import FHW.Definability.Families

/-!
# Monotone families of nowhere dense sets

Blueprint chapter `chap:sbct-one` (`blueprint/src/chapters/sbct-one-dim.tex`), following
Section 3 of Hieronymi–Walsberg.

A one-parameter family is a map `A : ℝ → Set ℝ` with union `⋃ t > 0, A t`; see
`FHW.Definability.Families`.
-/

namespace FHW

open Set

/-- The chain order `≺_A` of a one-parameter family `A` (Definition `def:chain-prec`). -/
def chainPrec (A : ℝ → Set ℝ) (e e' : ℝ) : Prop :=
  e ∈ ⋃ t > 0, A t ∧ e' ∈ ⋃ t > 0, A t ∧
    ((∃ t > 0, e ∈ A t ∧ e' ∉ A t) ∨ ((∀ t > 0, (e ∈ A t ↔ e' ∈ A t)) ∧ e < e'))

/-- In a monotone family, the sets `T(e) = {t > 0 | e ∈ A t}` form a chain: if `e ∈ A t` and
`e' ∉ A t`, then every member `A s` containing `e'` contains `e`. -/
private theorem mem_of_chain {A : ℝ → Set ℝ} (hmono : FamilyIncreasing A ∨ FamilyDecreasing A)
    {e e' t s : ℝ} (ht : 0 < t) (hs : 0 < s) (he : e ∈ A t) (he' : e' ∉ A t)
    (he's : e' ∈ A s) : e ∈ A s := by
  by_contra hes
  rcases hmono with hinc | hdec
  · rcases le_total t s with hts | hst
    · exact hes (hinc ht hts he)
    · exact he' (hinc hs hst he's)
  · rcases le_total t s with hts | hst
    · exact he' (hdec ht hts he's)
    · exact hes (hdec hs hst he)

/-- Lemma `lem:chain-order`: for a monotone family of finite sets with infinite union, the chain
order is an ω-order on the union. -/
theorem isOmegaOrder_chainPrec {A : ℝ → Set ℝ}
    (hmono : FamilyIncreasing A ∨ FamilyDecreasing A) (hfin : ∀ t > 0, (A t).Finite)
    (hinf : (⋃ t > 0, A t).Infinite) : IsOmegaOrder (⋃ t > 0, A t) (chainPrec A) := by
  refine isOmegaOrder_of_finite_initSeg hinf (fun x y h ↦ ⟨h.1, h.2.1⟩) ?_ ?_ ?_ ?_
  · -- irreflexive
    rintro x ⟨-, -, ⟨t, -, hx, hx'⟩ | ⟨-, hlt⟩⟩
    · exact hx' hx
    · exact lt_irrefl x hlt
  · -- transitive
    rintro x y z ⟨hx, -, hxy⟩ ⟨-, hz, hyz⟩
    refine ⟨hx, hz, ?_⟩
    rcases hxy with ⟨t, ht, hxt, hyt⟩ | ⟨hxy, hlt⟩
    · refine Or.inl ⟨t, ht, hxt, fun hzt ↦ hyt ?_⟩
      rcases hyz with ⟨s, hs, hys, hzs⟩ | ⟨hyz, -⟩
      · exact mem_of_chain hmono hs ht hys hzs hzt
      · exact (hyz t ht).2 hzt
    · rcases hyz with ⟨s, hs, hys, hzs⟩ | ⟨hyz, hlt'⟩
      · exact Or.inl ⟨s, hs, (hxy s hs).2 hys, hzs⟩
      · exact Or.inr ⟨fun t ht ↦ (hxy t ht).trans (hyz t ht), hlt.trans hlt'⟩
  · -- total
    intro e he e' he' hne
    by_cases h1 : ∃ t > 0, e ∈ A t ∧ e' ∉ A t
    · exact Or.inl ⟨he, he', Or.inl h1⟩
    by_cases h2 : ∃ t > 0, e' ∈ A t ∧ e ∉ A t
    · exact Or.inr ⟨he', he, Or.inl h2⟩
    have hiff : ∀ t > 0, (e ∈ A t ↔ e' ∈ A t) := fun t ht ↦
      ⟨fun h ↦ Classical.byContradiction fun h' ↦ h1 ⟨t, ht, h, h'⟩,
        fun h ↦ Classical.byContradiction fun h' ↦ h2 ⟨t, ht, h, h'⟩⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl ⟨he, he', Or.inr ⟨hiff, hlt⟩⟩
    · exact Or.inr ⟨he', he, Or.inr ⟨fun t ht ↦ (hiff t ht).symm, hlt⟩⟩
  · -- the predecessors of `e ∈ A t₀` lie in `A t₀`
    intro e he
    obtain ⟨t₀, ht₀, he₀⟩ := mem_iUnion₂.1 he
    refine (hfin t₀ ht₀).subset fun e' h ↦ ?_
    have h : chainPrec A e' e := h
    rcases h with ⟨-, -, ⟨t, ht, he't, het⟩ | ⟨hiff, -⟩⟩
    · exact mem_of_chain hmono ht ht₀ he't het he₀
    · exact (hiff t₀ ht₀).2 he₀

namespace DefStructure

variable {S : DefStructure}

/-- Membership in a definable family as an atom: `0 < x j ∧ x i ∈ A (x j)`. -/
private theorem famMem {A : ℝ → Set ℝ} (hA : S.DefFamily A) {β : Type} [Finite β] (i j : β) :
    S.DefPred fun x : β → ℝ ↦ 0 < x j ∧ x i ∈ A (x j) := by
  have h : S.DefPred fun x : Fin 2 → ℝ ↦ 0 < x 1 ∧ x 0 ∈ A (x 1) := hA
  exact (h.reindex ![i, j]).of_iff fun _ ↦ Iff.rfl

/-- Lemma `lem:chain-def`: the union of a definable family is definable. -/
theorem def_iUnion_family {A : ℝ → Set ℝ} (hA : S.DefFamily A) :
    S.Def {x : Fin 1 → ℝ | x 0 ∈ ⋃ t > 0, A t} := by
  refine DefPred.of_iff (famMem hA (some 0 : Option (Fin 1)) none).exists_option fun x ↦ ?_
  change (∃ t, 0 < t ∧ x 0 ∈ A t) ↔ x 0 ∈ ⋃ t > 0, A t
  simp only [mem_iUnion, exists_prop]

/-- Lemma `lem:chain-def`: the chain order of a definable family is definable. -/
theorem def_chainPrec {A : ℝ → Set ℝ} (hA : S.DefFamily A) :
    S.Def {x : Fin 2 → ℝ | chainPrec A (x 0) (x 1)} := by
  have hE := def_iUnion_family hA
  -- in `Option (Fin 2)`, `none` is the parameter `t`
  have hm : ∀ i : Fin 2, S.DefPred fun y : Option (Fin 2) → ℝ ↦
      0 < y none ∧ y (some i) ∈ A (y none) := fun i ↦ famMem hA (some i) none
  have h1 := ((hm 0).and (hm 1).not).exists_option
  have h2 := ((DefPred.const_lt 0 (none : Option (Fin 2))).imp ((hm 0).iff (hm 1))).forall_option
  refine DefPred.of_iff ((DefPred.mem hE (0 : Fin 2)).and ((DefPred.mem hE (1 : Fin 2)).and
    (h1.or (h2.and (DefPred.lt 0 1))))) fun x ↦ ?_
  change (x 0 ∈ ⋃ t > 0, A t ∧ x 1 ∈ ⋃ t > 0, A t ∧
      ((∃ t, (0 < t ∧ x 0 ∈ A t) ∧ ¬(0 < t ∧ x 1 ∈ A t)) ∨
        ((∀ t, 0 < t → ((0 < t ∧ x 0 ∈ A t) ↔ (0 < t ∧ x 1 ∈ A t))) ∧ x 0 < x 1))) ↔
    chainPrec A (x 0) (x 1)
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ or_congr ?_ (and_congr_left fun _ ↦ ?_)
  · exact exists_congr fun t ↦ ⟨fun ⟨⟨ht, h0⟩, h1⟩ ↦ ⟨ht, h0, fun h ↦ h1 ⟨ht, h⟩⟩,
      fun ⟨ht, h0, h1⟩ ↦ ⟨⟨ht, h0⟩, fun h ↦ h1 h.2⟩⟩
  · exact forall_congr' fun t ↦ imp_congr_right fun ht ↦ by
      rw [and_iff_right ht, and_iff_right ht]

/-- Lemma `lem:finite-family` (Hieronymi–Walsberg, Lemma 3.1): under `NoDense(S)`, the union of a
definable monotone family of finite sets is nowhere dense. -/
theorem isNowhereDense_iUnion_of_finite (hND : S.NoDenseOmega) {A : ℝ → Set ℝ}
    (hA : S.DefFamily A) (hmono : FamilyIncreasing A ∨ FamilyDecreasing A)
    (hfin : ∀ t > 0, (A t).Finite) : IsNowhereDense (⋃ t > 0, A t) := by
  by_contra hnd
  obtain ⟨u, v, huv, hdense, hinf⟩ :=
    exists_dense_Ioo_of_interior_closure (nonempty_iff_ne_empty.2 hnd)
  exact hND _ ⟨def_iUnion_family hA, ⟨u, v, huv, hdense⟩,
    ⟨chainPrec A, isOmegaOrder_chainPrec hmono hfin hinf, def_chainPrec hA⟩⟩

/-- The gap lengths of a closed, bounded, infinite set `C` with empty interior: `Λ(C) ∩ [δ, ∞)`
is finite and `Λ(C) ∩ (0, δ)` is nonempty (proof of `lem:dichotomy`). -/
private theorem gapLengths_spec {C : Set ℝ} (hC : IsClosed C) (hCb : Bornology.IsBounded C)
    (hCinf : C.Infinite) (hCint : interior C = ∅) {δ : ℝ} (hδ : 0 < δ) :
    (gapLengths C ∩ Ici δ).Finite ∧ (gapLengths C ∩ Ioo 0 δ).Nonempty := by
  have hCI := hCb.subset_Icc_sInf_sSup
  constructor
  · -- the left endpoints `a` of gaps `(a, b)` with `a + δ ≤ b` are `δ`-separated
    have key : ∀ a a', (a ∈ C ∧ ∃ b ∈ C, a + δ ≤ b ∧ C ∩ Ioo a b = ∅) → a' ∈ C → a < a' →
        a + δ ≤ a' := by
      rintro a a' ⟨-, b, -, hab, hb⟩ ha' hlt
      exact hab.trans (not_lt.1 fun h ↦ (eq_empty_iff_forall_notMem.1 hb a') ⟨ha', hlt, h⟩)
    have hGfin : {a | a ∈ C ∧ ∃ b ∈ C, a + δ ≤ b ∧ C ∩ Ioo a b = ∅}.Finite := by
      refine finite_of_separated (fun a ha ↦ hCI ha.1) hδ fun a ha a' ha' hne ↦ ?_
      rcases lt_or_gt_of_ne hne with h | h
      · rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)]
        linarith [key a a' ha ha'.1 h]
      · rw [abs_of_pos (sub_pos.2 h)]
        linarith [key a' a ha' ha.1 h]
    -- a gap `(a, a + ℓ)` with `ℓ ≥ δ` has `ℓ = inf (C ∩ (a, ∞)) - a`
    refine (hGfin.image fun a ↦ sInf (C ∩ Ioi a) - a).subset ?_
    rintro ℓ ⟨⟨hℓ, a, ha, haℓ, hgap⟩, hδℓ⟩
    refine ⟨a, ⟨ha, a + ℓ, haℓ, show a + δ ≤ a + ℓ by linarith [mem_Ici.1 hδℓ], hgap⟩, ?_⟩
    have hleast : IsLeast (C ∩ Ioi a) (a + ℓ) := by
      refine ⟨⟨haℓ, show a < a + ℓ by linarith⟩, fun y hy ↦ not_lt.1 fun h ↦ ?_⟩
      exact (eq_empty_iff_forall_notMem.1 hgap y) ⟨hy.1, hy.2, h⟩
    change sInf (C ∩ Ioi a) - a = ℓ
    rw [hleast.csInf_eq]
    ring
  · -- two points of `C` at distance `< δ`, and a gap between them
    obtain ⟨x, hx, y, hy, hxy, hyx⟩ : ∃ x ∈ C, ∃ y ∈ C, x < y ∧ y - x < δ := by
      by_contra hcon
      refine hCinf (finite_of_separated hCI hδ fun x hx y hy hne ↦ ?_)
      rcases lt_or_gt_of_ne hne with h | h
      · rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)]
        exact not_lt.1 fun h' ↦ hcon ⟨x, hx, y, hy, h, h'⟩
      · rw [abs_of_pos (sub_pos.2 h)]
        exact not_lt.1 fun h' ↦ hcon ⟨y, hy, x, hx, h, h'⟩
    obtain ⟨z, hz, hzC⟩ : ∃ z ∈ Ioo x y, z ∉ C := by
      refine not_subset.1 fun hsub ↦ ?_
      have h := interior_maximal hsub isOpen_Ioo
      rw [hCint] at h
      exact h (show (x + y) / 2 ∈ Ioo x y from ⟨by linarith, by linarith⟩)
    obtain ⟨a, b, ha, hb, hxa, hab, hby, hgap⟩ :
        ∃ a b, a ∈ C ∧ b ∈ C ∧ x ≤ a ∧ a < b ∧ b ≤ y ∧ C ∩ Ioo a b = ∅ := by
      obtain ⟨ha, hb, hxa, haz, hzb, hby, hgap⟩ :=
        exists_gap_between hC hx hy hzC hz.1 hz.2 rfl rfl
      exact ⟨_, _, ha, hb, hxa, haz.trans hzb, hby, hgap⟩
    have hb' : a + (b - a) = b := by ring
    exact ⟨b - a, ⟨sub_pos.2 hab, a, ha, hb'.symm ▸ hb, hb'.symm ▸ hgap⟩, sub_pos.2 hab,
      by linarith⟩

/-- The gap lengths of a definable `C ⊆ ℝ` form a definable set (proof of `lem:dichotomy`). -/
private theorem def_gapLengths (hS : S.ExpandsAdd) {C : Set ℝ}
    (hC : S.Def {x : Fin 1 → ℝ | x 0 ∈ C}) : S.Def {x : Fin 1 → ℝ | x 0 ∈ gapLengths C} := by
  have hadd : S.DefPred fun x : Fin 3 → ℝ ↦ x 2 = x 0 + x 1 := hS.def_add
  -- `ℓ = x 0`; then `a`, `b`, `y` are added in this order, each as `none`
  have hy := ((DefPred.mem hC (none : Option (Option (Option (Fin 1))))).imp
    ((DefPred.lt (some (some none)) none).and (DefPred.lt none (some none))).not).forall_option
  have hb := (((hadd.reindex
    (![some none, some (some 0), none] : Fin 3 → Option (Option (Fin 1)))).and
    (DefPred.mem hC none)).and hy).exists_option
  refine DefPred.of_iff ((DefPred.const_lt 0 (0 : Fin 1)).and
    ((DefPred.mem hC (none : Option (Fin 1))).and hb).exists_option) fun x ↦ ?_
  change (0 < x 0 ∧ ∃ a, a ∈ C ∧ ∃ b, (b = a + x 0 ∧ b ∈ C) ∧
      ∀ y, y ∈ C → ¬(a < y ∧ y < b)) ↔
    0 < x 0 ∧ ∃ a ∈ C, a + x 0 ∈ C ∧ C ∩ Ioo a (a + x 0) = ∅
  constructor
  · rintro ⟨hℓ, a, ha, b, ⟨rfl, hb⟩, hy⟩
    exact ⟨hℓ, a, ha, hb, eq_empty_iff_forall_notMem.2 fun y hy' ↦ hy y hy'.1 hy'.2⟩
  · rintro ⟨hℓ, a, ha, hb, hgap⟩
    exact ⟨hℓ, a, ha, _, ⟨rfl, hb⟩, fun y hyC hy' ↦
      eq_empty_iff_forall_notMem.1 hgap y ⟨hyC, hy'⟩⟩

/-- Lemma `lem:dichotomy` (Hieronymi–Walsberg, Lemma 3.2): if `S` expands `(ℝ, <, +)`, then every
definable bounded nowhere dense subset of `ℝ` is finite, or there is a definable `L ⊆ (0, ∞)` such
that `L ∩ [δ, ∞)` is finite and `L ∩ (0, δ)` is nonempty for every `δ > 0`. -/
theorem dichotomy (hS : S.ExpandsAdd) :
    (∀ X : Set ℝ, Bornology.IsBounded X → IsNowhereDense X →
        S.Def {x : Fin 1 → ℝ | x 0 ∈ X} → X.Finite) ∨
      ∃ L : Set ℝ, L ⊆ Ioi 0 ∧ S.Def {x : Fin 1 → ℝ | x 0 ∈ L} ∧
        ∀ δ > 0, (L ∩ Ici δ).Finite ∧ (L ∩ Ioo 0 δ).Nonempty := by
  by_cases h : ∀ X : Set ℝ, Bornology.IsBounded X → IsNowhereDense X →
      S.Def {x : Fin 1 → ℝ | x 0 ∈ X} → X.Finite
  · exact Or.inl h
  right
  obtain ⟨X, hXb, hXnd, hXdef, hXinf⟩ : ∃ X : Set ℝ, Bornology.IsBounded X ∧ IsNowhereDense X ∧
      S.Def {x : Fin 1 → ℝ | x 0 ∈ X} ∧ X.Infinite := by
    by_contra hcon
    exact h fun X h1 h2 h3 ↦ Set.not_infinite.1 fun h4 ↦ hcon ⟨X, h1, h2, h3, h4⟩
  -- `L = Λ(closure X)`
  exact ⟨gapLengths (closure X), fun ℓ h ↦ h.1, def_gapLengths hS (def_closure hS hXdef),
    fun δ hδ ↦ gapLengths_spec isClosed_closure hXb.closure (hXinf.mono subset_closure) hXnd hδ⟩

/-- `0 < x t ∧ x e ∈ E_{x h}(K (x t))` is definable (proof of `lem:net-family`). -/
private theorem defPred_endpoints (hS : S.ExpandsAdd) {K : ℝ → Set ℝ} (hK : S.DefFamily K)
    {β : Type} [Finite β] (e t h : β) :
    S.DefPred fun x : β → ℝ ↦ 0 < x t ∧ x e ∈ endpoints (K (x t)) (x h) := by
  -- in `Option β`, `none` is the bound variable `y`
  have hK' := famMem hK (none : Option β) (some t)
  have h1 := (hK'.imp ((DefPred.lt (some e) none).and
    (DefPred.lt_add hS none (some e) (some h))).not).forall_option
  have h2 := (hK'.imp ((DefPred.lt_add hS (some e) none (some h)).and
    (DefPred.lt none (some e))).not).forall_option
  refine ((famMem hK e t).and (h1.or h2)).of_iff fun x ↦ ?_
  change ((0 < x t ∧ x e ∈ K (x t)) ∧
      ((∀ y, (0 < x t ∧ y ∈ K (x t)) → ¬(x e < y ∧ y < x e + x h)) ∨
        (∀ y, (0 < x t ∧ y ∈ K (x t)) → ¬(x e < y + x h ∧ y < x e)))) ↔
    0 < x t ∧ x e ∈ K (x t) ∧ (K (x t) ∩ Ioo (x e) (x e + x h) = ∅ ∨
      K (x t) ∩ Ioo (x e - x h) (x e) = ∅)
  constructor
  · rintro ⟨⟨ht, he⟩, h | h⟩
    · exact ⟨ht, he, Or.inl (eq_empty_iff_forall_notMem.2 fun y hy ↦ h y ⟨ht, hy.1⟩ hy.2)⟩
    · exact ⟨ht, he, Or.inr (eq_empty_iff_forall_notMem.2 fun y hy ↦
        h y ⟨ht, hy.1⟩ ⟨sub_lt_iff_lt_add.1 hy.2.1, hy.2.2⟩)⟩
  · rintro ⟨ht, he, h | h⟩
    · exact ⟨⟨ht, he⟩, Or.inl fun y hy hy' ↦ eq_empty_iff_forall_notMem.1 h y ⟨hy.2, hy'⟩⟩
    · exact ⟨⟨ht, he⟩, Or.inr fun y hy hy' ↦
        eq_empty_iff_forall_notMem.1 h y ⟨hy.2, sub_lt_iff_lt_add.2 hy'.1, hy'.2⟩⟩

/-- The `δ ∈ (0, 1]` for which `E_δ(K)` is an `ε`-net of `K` (proof of `lem:net-family`). -/
private def netParams (K : Set ℝ) (ε : ℝ) : Set ℝ :=
  {δ | 0 < δ ∧ δ ≤ 1 ∧ ∀ x ∈ K, ∃ e ∈ endpoints K δ, |x - e| < ε}

/-- Lemma `lem:net-family`: a definable family of compact nowhere dense sets `K t` has a
definable family of finite `t`-nets `B t ⊆ K t`. -/
theorem exists_net_family (hS : S.ExpandsAdd) {K : ℝ → Set ℝ} (hK : S.DefFamily K)
    (hcpt : ∀ t > 0, IsCompact (K t)) (hnd : ∀ t > 0, IsNowhereDense (K t)) :
    ∃ B : ℝ → Set ℝ, S.DefFamily B ∧
      ∀ t > 0, B t ⊆ K t ∧ (B t).Finite ∧ ∀ x ∈ K t, ∃ e ∈ B t, |x - e| < t := by
  have hne : ∀ t > 0, (netParams (K t) t).Nonempty := fun t ht ↦ by
    obtain ⟨δ, ⟨hδ, hδ1⟩, h⟩ := exists_endpoints_dense (hcpt t ht) (hnd t ht) ht
    exact ⟨δ, hδ, hδ1, h⟩
  have hbdd : ∀ t, BddAbove (netParams (K t) t) := fun t ↦ ⟨1, fun δ h ↦ h.2.1⟩
  have hpos : ∀ t > 0, 0 < sSup (netParams (K t) t) := fun t ht ↦ by
    obtain ⟨δ, hδ⟩ := hne t ht
    exact hδ.1.trans_le (le_csSup (hbdd t) hδ)
  -- `B t = E_{g(t)/2}(K t)` with `g(t) = sup Δ_t`
  refine ⟨fun t ↦ endpoints (K t) (sSup (netParams (K t) t) / 2), ?_, fun t ht ↦
    ⟨fun e he ↦ he.1, endpoints_finite (hcpt t ht).isBounded (half_pos (hpos t ht)), ?_⟩⟩
  · -- `0 < t ∧ δ ∈ Δ_t`, in `Option (Fin 2)` with `δ = none`, `t = some 1`
    have hΔ : S.DefPred fun y : Option (Fin 2) → ℝ ↦
        0 < y (some 1) ∧ y none ∈ netParams (K (y (some 1))) (y (some 1)) := by
      -- `x` is added as `none`, then `e` as `none`
      have he := ((defPred_endpoints hS hK (none : Option (Option (Option (Fin 2))))
        (some (some (some 1))) (some (some none))).and
        (DefPred.abs_sub_lt hS (some none) none (some (some (some 1))))).exists_option
      have hx :=
        ((famMem hK (none : Option (Option (Fin 2))) (some (some 1))).imp he).forall_option
      refine ((DefPred.const_lt 0 (some 1 : Option (Fin 2))).and ((DefPred.const_lt 0 none).and
        ((DefPred.const_lt 1 none).not.and hx))).of_iff fun y ↦ ?_
      change (0 < y (some 1) ∧ 0 < y none ∧ ¬1 < y none ∧
          ∀ x, (0 < y (some 1) ∧ x ∈ K (y (some 1))) → ∃ e, (0 < y (some 1) ∧
            e ∈ endpoints (K (y (some 1))) (y none)) ∧ |x - e| < y (some 1)) ↔
        0 < y (some 1) ∧ 0 < y none ∧ y none ≤ 1 ∧ ∀ x ∈ K (y (some 1)),
          ∃ e ∈ endpoints (K (y (some 1))) (y none), |x - e| < y (some 1)
      constructor
      · rintro ⟨ht, hδ, hδ1, h⟩
        refine ⟨ht, hδ, not_lt.1 hδ1, fun x hx ↦ ?_⟩
        obtain ⟨e, ⟨-, he⟩, hxe⟩ := h x ⟨ht, hx⟩
        exact ⟨e, he, hxe⟩
      · rintro ⟨ht, hδ, hδ1, h⟩
        refine ⟨ht, hδ, not_lt.2 hδ1, fun x hx ↦ ?_⟩
        obtain ⟨e, he, hxe⟩ := h x hx.2
        exact ⟨e, ⟨ht, he⟩, hxe⟩
    -- `e ∈ B t ↔ ∃ s h, IsLUB Δ_t s ∧ s = h + h ∧ e ∈ E_h(K t)`; in `Option (Option (Fin 2))`,
    -- `h = none`, `s = some none`, `e = some (some 0)`, `t = some (some 1)`
    have hlub := (DefPred.isLUB hΔ).reindex (some : Option (Fin 2) → Option (Option (Fin 2)))
    have hadd : S.DefPred fun x : Fin 3 → ℝ ↦ x 2 = x 0 + x 1 := hS.def_add
    refine (((hlub.and (hadd.reindex
      (![none, none, some none] : Fin 3 → Option (Option (Fin 2))))).and
      (defPred_endpoints hS hK (some (some 0)) (some (some 1)) none)).exists_option.exists_option
      ).of_iff fun x ↦ ?_
    change (∃ s h, (IsLUB {δ | 0 < x 1 ∧ δ ∈ netParams (K (x 1)) (x 1)} s ∧ s = h + h) ∧
        0 < x 1 ∧ x 0 ∈ endpoints (K (x 1)) h) ↔
      0 < x 1 ∧ x 0 ∈ endpoints (K (x 1)) (sSup (netParams (K (x 1)) (x 1)) / 2)
    have hset : ∀ t, 0 < t → {δ | 0 < t ∧ δ ∈ netParams (K t) t} = netParams (K t) t :=
      fun t ht ↦ ext fun δ ↦ and_iff_right ht
    constructor
    · rintro ⟨s, h, ⟨hs, rfl⟩, ht, he⟩
      rw [hset _ ht] at hs
      have h2 : sSup (netParams (K (x 1)) (x 1)) / 2 = h := by
        rw [(isLUB_csSup (hne _ ht) (hbdd _)).unique hs]
        ring
      exact ⟨ht, h2 ▸ he⟩
    · rintro ⟨ht, he⟩
      refine ⟨sSup (netParams (K (x 1)) (x 1)), sSup (netParams (K (x 1)) (x 1)) / 2,
        ⟨?_, (add_halves _).symm⟩, ht, he⟩
      rw [hset _ ht]
      exact isLUB_csSup (hne _ ht) (hbdd _)
  · -- `g(t)/2 ∈ Δ_t`, since `E_δ(K t)` grows as `δ` decreases
    obtain ⟨δ, hδ, hlt⟩ := exists_lt_of_lt_csSup (hne t ht) (half_lt_self (hpos t ht))
    intro x hx
    obtain ⟨e, he, hxe⟩ := hδ.2.2 x hx
    exact ⟨e, endpoints_subset_of_le hlt.le he, hxe⟩

/-- Lemma `lem:decreasing-nd` (Hieronymi–Walsberg, Lemma 3.3): the union of a definable
decreasing family of nowhere dense sets is nowhere dense. -/
theorem isNowhereDense_iUnion_of_decreasing (hS : S.ExpandsAdd) (hND : S.NoDenseOmega)
    {A : ℝ → Set ℝ} (hA : S.DefFamily A) (hdec : FamilyDecreasing A)
    (hnd : ∀ t > 0, IsNowhereDense (A t)) : IsNowhereDense (⋃ t > 0, A t) := by
  by_contra hcon
  obtain ⟨u, v, huv, hdense, -⟩ :=
    exists_dense_Ioo_of_interior_closure (nonempty_iff_ne_empty.2 hcon)
  -- `K t = closure (A t ∩ (u, v))`
  obtain ⟨K, hK⟩ : ∃ K : ℝ → Set ℝ, K = fun t ↦ closure (A t ∩ Ioo u v) := ⟨_, rfl⟩
  have hKdef : S.DefFamily K := by
    rw [hK]
    exact (hA.inter_Ioo u v).closure hS
  have hKcpt : ∀ t > 0, IsCompact (K t) := fun t _ ↦ by
    rw [hK]
    exact isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_right.trans Ioo_subset_Icc_self) isClosed_Icc)
  have hKnd : ∀ t > 0, IsNowhereDense (K t) := fun t ht ↦ by
    rw [hK]
    exact ((hnd t ht).mono inter_subset_left).closure
  have hKdec : FamilyDecreasing K := fun t t' ht htt' ↦ by
    rw [hK]
    exact closure_mono (inter_subset_inter_left _ (hdec ht htt'))
  -- `⋃ K` is dense in `(u, v)`
  have hKdense : ¬IsNowhereDense (⋃ t > 0, K t) := by
    refine (Ioo_subset_closure_of_forall_Ioo huv fun a b hab hsub ↦ ?_).2
    obtain ⟨y, hy, hyab⟩ := hdense a b hab hsub
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    refine ⟨y, mem_iUnion₂.2 ⟨t, ht, ?_⟩, hyab⟩
    rw [hK]
    exact subset_closure ⟨hyt, hsub hyab⟩
  apply hKdense
  rcases dichotomy hS with h1 | ⟨L, hL0, hLdef, hL⟩
  · -- case (1): every `K t` is finite
    exact isNowhereDense_iUnion_of_finite hND hKdef (Or.inr hKdec) fun t ht ↦
      h1 _ (hKcpt t ht).isBounded (hKnd t ht) (hKdef.def_mem ht)
  · -- case (2): `F t = ⋃ {B s | s ∈ L, s ≥ t}` for finite nets `B s` of `K s`
    obtain ⟨B, hBdef, hB⟩ := exists_net_family hS hKdef hKcpt hKnd
    obtain ⟨F, hF⟩ : ∃ F : ℝ → Set ℝ, F = fun t ↦ {e | ∃ s, s ∈ L ∧ t ≤ s ∧ e ∈ B s} :=
      ⟨_, rfl⟩
    have hFfin : ∀ t > 0, (F t).Finite := fun t ht ↦ by
      refine ((hL t ht).1.biUnion fun s hs ↦ (hB s (hL0 hs.1)).2.1).subset ?_
      rw [hF]
      rintro e ⟨s, hsL, hts, he⟩
      exact mem_iUnion₂.2 ⟨s, ⟨hsL, hts⟩, he⟩
    have hFdec : FamilyDecreasing F := fun t t' _ htt' ↦ by
      rw [hF]
      rintro e ⟨s, hsL, hts, he⟩
      exact ⟨s, hsL, htt'.trans hts, he⟩
    have hFdef : S.DefFamily F := by
      -- in `Option (Fin 2)`, `s = none`, `e = some 0`, `t = some 1`
      rw [hF]
      refine ((DefPred.const_lt 0 (1 : Fin 2)).and ((DefPred.mem hLdef none).and
        ((DefPred.le (some 1) none).and (famMem hBdef (some 0) none))).exists_option).of_iff
        fun x ↦ ?_
      change (0 < x 1 ∧ ∃ s, s ∈ L ∧ x 1 ≤ s ∧ 0 < s ∧ x 0 ∈ B s) ↔
        0 < x 1 ∧ ∃ s, s ∈ L ∧ x 1 ≤ s ∧ x 0 ∈ B s
      constructor
      · rintro ⟨ht, s, hsL, hts, -, he⟩
        exact ⟨ht, s, hsL, hts, he⟩
      · rintro ⟨ht, s, hsL, hts, he⟩
        exact ⟨ht, s, hsL, hts, hL0 hsL, he⟩
    have hFnd := isNowhereDense_iUnion_of_finite hND hFdef (Or.inr hFdec) hFfin
    -- `⋃ K ⊆ closure (⋃ F)`
    have hsub : (⋃ t > 0, K t) ⊆ closure (⋃ t > 0, F t) := by
      intro x hx
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
      refine Real.mem_closure_iff.2 fun ε hε ↦ ?_
      obtain ⟨s, hsL, hs0, hs⟩ := (hL (min t ε) (lt_min ht hε)).2
      obtain ⟨e, heB, hxe⟩ :=
        (hB s hs0).2.2 x (hKdec hs0 (hs.le.trans (min_le_left _ _)) hxt)
      refine ⟨e, mem_iUnion₂.2 ⟨s, hs0, ?_⟩, ?_⟩
      · rw [hF]
        exact ⟨s, hsL, le_rfl, heB⟩
      · rw [abs_sub_comm]
        exact hxe.trans (hs.trans_le (min_le_right _ _))
    exact hFnd.closure.mono hsub

/-- The `t > 0` for which `A t` is an `ε`-net of `(u, v)` (proof of `lem:increasing-nd`). -/
private def netTimes (A : ℝ → Set ℝ) (u v ε : ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∀ x ∈ Ioo u v, ∃ a ∈ A t, |x - a| < ε}

/-- Lemma `lem:increasing-nd` (Hieronymi–Walsberg, Lemma 3.3): the union of a definable
increasing family of nowhere dense sets is nowhere dense. -/
theorem isNowhereDense_iUnion_of_increasing (hS : S.ExpandsAdd) (hND : S.NoDenseOmega)
    {A : ℝ → Set ℝ} (hA : S.DefFamily A) (hinc : FamilyIncreasing A)
    (hnd : ∀ t > 0, IsNowhereDense (A t)) : IsNowhereDense (⋃ t > 0, A t) := by
  by_contra hcon
  obtain ⟨u, v, huv, hdense, -⟩ :=
    exists_dense_Ioo_of_interior_closure (nonempty_iff_ne_empty.2 hcon)
  have hne : ∀ ε > 0, (netTimes A u v ε).Nonempty := fun ε hε ↦
    exists_dense_member hinc huv hdense hε
  have hbdd : ∀ ε, BddBelow (netTimes A u v ε) := fun ε ↦ ⟨0, fun t ht ↦ ht.1.le⟩
  have hf0 : ∀ ε > 0, 0 ≤ sInf (netTimes A u v ε) := fun ε hε ↦
    le_csInf (hne ε hε) fun t ht ↦ ht.1.le
  -- `B ε = A (f ε + 1)` with `f ε = inf T_ε`
  obtain ⟨B, hB⟩ : ∃ B : ℝ → Set ℝ, B = fun ε ↦ A (sInf (netTimes A u v ε) + 1) := ⟨_, rfl⟩
  have hBnet : ∀ ε > 0, ∀ x ∈ Ioo u v, ∃ a ∈ B ε, |x - a| < ε := fun ε hε x hx ↦ by
    obtain ⟨t, ht, htlt⟩ :=
      exists_lt_of_csInf_lt (hne ε hε) (lt_add_one (sInf (netTimes A u v ε)))
    obtain ⟨a, ha, hxa⟩ := ht.2 x hx
    rw [hB]
    exact ⟨a, hinc ht.1 htlt.le ha, hxa⟩
  have hBdec : FamilyDecreasing B := fun ε ε' hε hle ↦ by
    have hle' : sInf (netTimes A u v ε') ≤ sInf (netTimes A u v ε) := by
      refine csInf_le_csInf (hbdd ε') (hne ε hε) fun t ht ↦ ⟨ht.1, fun x hx ↦ ?_⟩
      obtain ⟨a, ha, hxa⟩ := ht.2 x hx
      exact ⟨a, ha, hxa.trans_le hle⟩
    rw [hB]
    exact hinc (by linarith [hf0 ε' (hε.trans_le hle)]) (by linarith)
  have hBnd : ∀ ε > 0, IsNowhereDense (B ε) := fun ε hε ↦ by
    rw [hB]
    exact hnd _ (by linarith [hf0 ε hε])
  have hBdef : S.DefFamily B := by
    -- `t ∈ T_ε`, in `Option (Fin 2)` with `t = none`, `ε = some 1`
    have hT : S.DefPred fun y : Option (Fin 2) → ℝ ↦ y none ∈ netTimes A u v (y (some 1)) := by
      -- `x` is added as `none`, then `a` as `none`
      have ha := ((famMem hA (none : Option (Option (Option (Fin 2)))) (some (some none))).and
        (DefPred.abs_sub_lt hS (some none) none (some (some (some 1))))).exists_option
      have hx := (((DefPred.const_lt u (none : Option (Option (Fin 2)))).and
        (DefPred.lt_const none v)).imp ha).forall_option
      refine ((DefPred.const_lt 0 (none : Option (Fin 2))).and hx).of_iff fun y ↦ ?_
      change (0 < y none ∧ ∀ x, (u < x ∧ x < v) → ∃ a, (0 < y none ∧ a ∈ A (y none)) ∧
          |x - a| < y (some 1)) ↔
        0 < y none ∧ ∀ x ∈ Ioo u v, ∃ a ∈ A (y none), |x - a| < y (some 1)
      constructor
      · rintro ⟨ht, h⟩
        refine ⟨ht, fun x hx ↦ ?_⟩
        obtain ⟨a, ⟨-, ha⟩, hxa⟩ := h x hx
        exact ⟨a, ha, hxa⟩
      · rintro ⟨ht, h⟩
        refine ⟨ht, fun x hx ↦ ?_⟩
        obtain ⟨a, ha, hxa⟩ := h x hx
        exact ⟨a, ⟨ht, ha⟩, hxa⟩
    -- `z ∈ B ε ↔ ∃ m p, IsGLB T_ε m ∧ p = m + 1 ∧ z ∈ A p`; in `Option (Option (Fin 2))`,
    -- `p = none`, `m = some none`, `z = some (some 0)`, `ε = some (some 1)`
    have hglb := (DefPred.isGLB hT).reindex (some : Option (Fin 2) → Option (Option (Fin 2)))
    have hp : S.DefPred fun w : Option (Option (Fin 2)) → ℝ ↦ w none = w (some none) + 1 := by
      have hadd : S.DefPred fun x : Fin 3 → ℝ ↦ x 2 = x 0 + x 1 := hS.def_add
      refine ((DefPred.eq_const none (1 : ℝ)).and (hadd.reindex
        (![some (some none), none, some none] : Fin 3 → Option (Option (Option (Fin 2)))))
        ).exists_option.of_iff fun w ↦ ?_
      change (∃ c, c = 1 ∧ w none = w (some none) + c) ↔ _
      constructor
      · rintro ⟨c, rfl, h⟩
        exact h
      · intro h
        exact ⟨1, rfl, h⟩
    rw [hB]
    refine ((DefPred.const_lt 0 (1 : Fin 2)).and ((hglb.and hp).and
      (famMem hA (some (some 0)) none)).exists_option.exists_option).of_iff fun x ↦ ?_
    change (0 < x 1 ∧ ∃ m p, (IsGLB (netTimes A u v (x 1)) m ∧ p = m + 1) ∧ 0 < p ∧
        x 0 ∈ A p) ↔ 0 < x 1 ∧ x 0 ∈ A (sInf (netTimes A u v (x 1)) + 1)
    constructor
    · rintro ⟨hε, m, p, ⟨hm, rfl⟩, -, hx⟩
      rw [hm.unique (isGLB_csInf (hne _ hε) (hbdd _))] at hx
      exact ⟨hε, hx⟩
    · rintro ⟨hε, hx⟩
      exact ⟨hε, sInf (netTimes A u v (x 1)), sInf (netTimes A u v (x 1)) + 1,
        ⟨isGLB_csInf (hne _ hε) (hbdd _), rfl⟩, by linarith [hf0 _ hε], hx⟩
  -- `⋃ B` is nowhere dense, but dense in `(u, v)`
  have hBnd' := isNowhereDense_iUnion_of_decreasing hS hND hBdef hBdec hBnd
  refine (Ioo_subset_closure_of_forall_Ioo huv fun a b hab hsub ↦ ?_).2 hBnd'
  obtain ⟨y, hyB, hy⟩ :=
    hBnet ((b - a) / 2) (by linarith) ((a + b) / 2) (hsub ⟨by linarith, by linarith⟩)
  refine ⟨y, mem_iUnion₂.2 ⟨(b - a) / 2, by linarith, hyB⟩, ?_⟩
  rw [abs_lt] at hy
  constructor <;> linarith [hy.1, hy.2]

/-- Lemma `lem:two-param-nd` (Hieronymi–Walsberg, Lemma 3.4; FHW, Fact 3.4): the union of a
definable monotone two-parameter family of nowhere dense sets is nowhere dense. -/
theorem isNowhereDense_iUnion₂ (hS : S.ExpandsAdd) (hND : S.NoDenseOmega)
    {X : ℝ → ℝ → Set ℝ} (hX : S.DefFamily₂ X) (hmono : FamilyMonotone₂ X)
    (hnd : ∀ r > 0, ∀ s > 0, IsNowhereDense (X r s)) :
    IsNowhereDense (⋃ r > 0, ⋃ s > 0, X r s) := by
  have hdec : ∀ r > 0, FamilyDecreasing (X r) := fun r hr _ _ hs hss' ↦
    hmono hr le_rfl hs hss'
  have hYnd : ∀ r > 0, IsNowhereDense (⋃ s > 0, X r s) := fun r hr ↦
    isNowhereDense_iUnion_of_decreasing hS hND (hX.fix hr) (hdec r hr) (hnd r hr)
  have hinc : FamilyIncreasing fun r ↦ ⋃ s > 0, X r s := fun r r' hr hrr' ↦
    iUnion₂_mono fun s hs ↦ hmono hr hrr' hs le_rfl
  exact isNowhereDense_iUnion_of_increasing hS hND hX.iUnion hinc hYnd

end DefStructure

end FHW
