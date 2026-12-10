import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Elementary facts about ℝ

Blueprint chapter `chap:reals` (`blueprint/src/chapters/real-facts.tex`).
-/

namespace FHW

open Set

/-- Lemma `lem:gap`. -/
theorem exists_gap {F : Set ℝ} (hF : F.Finite) {d y : ℝ} (hdy : d < y) :
    ∃ w, d < w ∧ w ≤ y ∧ F ∩ Ioo d w = ∅ := by
  have hyG : y ∈ (F ∩ Ioo d y) ∪ {y} := mem_union_right _ (mem_singleton y)
  obtain ⟨w, hwG, hmin⟩ := Set.exists_min_image ((F ∩ Ioo d y) ∪ {y}) id
    ((hF.inter_of_left _).union (finite_singleton y)) ⟨y, hyG⟩
  have hwy : w ≤ y := hmin y hyG
  have hdw : d < w := by
    rcases hwG with ⟨-, hw, -⟩ | rfl
    · exact hw
    · exact hdy
  refine ⟨w, hdw, hwy, subset_empty_iff.1 ?_⟩
  rintro f ⟨hfF, hdf, hfw⟩
  exact absurd (hmin f (mem_union_left _ ⟨hfF, hdf, hfw.trans_le hwy⟩)) (not_le.2 hfw)

/-- Lemma `lem:consecutive`. -/
theorem exists_consecutive {F : Set ℝ} (hF : F.Finite) {x x' : ℝ} (hx' : x' ∈ F) (hxx' : x < x') :
    ∃ β ∈ F, x < β ∧ β ≤ x' ∧ F ∩ Ioo x β = ∅ := by
  obtain ⟨β, ⟨hβF, hxβ, hβx'⟩, hmin⟩ := Set.exists_min_image (F ∩ Ioc x x') id
    (hF.inter_of_left _) ⟨x', hx', hxx', le_rfl⟩
  refine ⟨β, hβF, hxβ, hβx', subset_empty_iff.1 ?_⟩
  rintro f ⟨hfF, hxf, hfβ⟩
  exact absurd (hmin f ⟨hfF, hxf, hfβ.le.trans hβx'⟩) (not_le.2 hfβ)

/-- Lemma `lem:interior`. -/
theorem exists_Ioo_subset_of_interior_nonempty {X : Set ℝ} (hX : (interior X).Nonempty) :
    ∃ κ μ, κ < μ ∧ Ioo κ μ ⊆ X := by
  obtain ⟨c, hc⟩ := hX
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  refine ⟨c - ε, c + ε, by linarith, ?_⟩
  rw [← Real.ball_eq_Ioo]
  exact hball.trans interior_subset

/-- Lemma `lem:open-right`. -/
theorem exists_Icc_subset_of_isOpen {V : Set ℝ} (hV : IsOpen V) {d : ℝ} (hd : d ∈ V) :
    ∃ t, d < t ∧ Icc d t ⊆ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV d hd
  refine ⟨d + ε / 2, by linarith, fun z hz ↦ hball ?_⟩
  rw [Real.ball_eq_Ioo]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- Lemma `lem:open-pi`: open subsets of `ℝ^ι` for a finite type `ι`. -/
theorem exists_forall_abs_sub_lt_subset {ι : Type*} [Finite ι] {W : Set (ι → ℝ)} (hW : IsOpen W)
    {x : ι → ℝ} (hx : x ∈ W) : ∃ ε > 0, ∀ z : ι → ℝ, (∀ j, |z j - x j| < ε) → z ∈ W := by
  cases nonempty_fintype ι
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW x hx
  refine ⟨ε, hε, fun z hz ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro j
  rw [Real.dist_eq]
  exact hz j

/-- Lemma `lem:nested`. -/
theorem exists_forall_mem_Ioo {p q : ℕ → ℝ} (hp : StrictMono p) (hq : StrictAnti q)
    (hpq : ∀ n, p n < q n) : ∃ c, ∀ n, p n < c ∧ c < q n := by
  have hlt : ∀ k n, p k < q n := by
    intro k n
    rcases le_total k n with hkn | hnk
    · exact (hp.monotone hkn).trans_lt (hpq n)
    · exact (hpq k).trans_le (hq.antitone hnk)
  have hbdd : BddAbove (range p) := ⟨q 0, by rintro _ ⟨k, rfl⟩; exact (hlt k 0).le⟩
  refine ⟨⨆ k, p k, fun n ↦ ⟨(hp (Nat.lt_add_one n)).trans_le (le_ciSup hbdd (n + 1)), ?_⟩⟩
  exact (ciSup_le fun k ↦ (hlt k (n + 1)).le).trans_lt (hq (Nat.lt_add_one n))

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

/-- Lemma `lem:dense-closure`: a set meeting every open subinterval of `(u, v)` is dense in
`(u, v)`; in particular it is not nowhere dense. -/
theorem Ioo_subset_closure_of_forall_Ioo {u v : ℝ} {E : Set ℝ} (huv : u < v)
    (h : ∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo u v → (E ∩ Ioo a b).Nonempty) :
    Ioo u v ⊆ closure E ∧ ¬IsNowhereDense E := by
  have hsub : Ioo u v ⊆ closure E := by
    intro x hx
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨y, hyE, hy⟩ := h (max u (x - ε)) (min v (x + ε))
      (max_lt (lt_min huv (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith)))
      (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _))
    have h1 : x - ε < y := lt_of_le_of_lt (le_max_right _ _) hy.1
    have h2 : y < x + ε := lt_of_lt_of_le hy.2 (min_le_right _ _)
    exact ⟨y, hyE, by rw [Real.dist_eq]; exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨hsub, fun hnd ↦ ?_⟩
  have hint : Ioo u v ⊆ interior (closure E) := interior_maximal hsub isOpen_Ioo
  have hnd' : interior (closure E) = ∅ := hnd
  rw [hnd'] at hint
  exact (nonempty_Ioo.2 huv).ne_empty (subset_empty_iff.1 hint)

/-- Lemma `lem:box-closure`: the closure of a set that is not nowhere dense contains an open box
`Q(a, b) = {z | ∀ i, a i < z i < b i}` with `a i < b i` for all `i`. -/
theorem exists_box_subset_closure {α : Type*} {A : Set (α → ℝ)}
    (hA : ¬IsNowhereDense A) :
    ∃ a b : α → ℝ, (∀ i, a i < b i) ∧ (univ.pi fun i ↦ Ioo (a i) (b i)) ⊆ closure A := by
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hA
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 isOpen_interior x hx
  have hε : ∀ i, ∃ ε > (0 : ℝ), i ∈ I → Ioo (x i - ε) (x i + ε) ⊆ u i := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hu i hi).1 (x i) (hu i hi).2
      exact ⟨ε, hε, fun _ ↦ by rwa [← Real.ball_eq_Ioo]⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hi⟩
  choose ε hε hsub using hε
  refine ⟨fun i ↦ x i - ε i, fun i ↦ x i + ε i, fun i ↦ by linarith [hε i], fun z hz ↦ ?_⟩
  exact interior_subset (hIu fun i hi ↦ hsub i (Finset.mem_coe.1 hi) (hz i (mem_univ i)))

end FHW
