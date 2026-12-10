import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Baire category and a Kuratowski–Ulam lemma

Blueprint chapter `chap:ku` (`blueprint/src/chapters/kuratowski-ulam.tex`).

The fibre of `A ⊆ ℝ^(Option α)` over `x ∈ ℝ^α` is `{t | Option.elim' t x ∈ A}`.
-/

namespace FHW

open Set

variable {α : Type*} [Finite α]

omit [Finite α] in
/-- Lemma `lem:ku-closed`: for a closed set `F ⊆ ℝ^(Option α)` with empty interior and `q < q'`,
the set of `x` whose fibre contains `(q, q')` is closed and nowhere dense. -/
theorem isNowhereDense_setOf_forall_mem_Ioo {F : Set (Option α → ℝ)} (hF : IsClosed F)
    (hint : interior F = ∅) {q q' : ℝ} (hqq' : q < q') :
    IsClosed {x : α → ℝ | ∀ t ∈ Ioo q q', Option.elim' t x ∈ F} ∧
      IsNowhereDense {x : α → ℝ | ∀ t ∈ Ioo q q', Option.elim' t x ∈ F} := by
  have hcont : ∀ t : ℝ, Continuous fun x : α → ℝ ↦ (Option.elim' t x : Option α → ℝ) := by
    intro t
    refine continuous_pi fun o ↦ ?_
    cases o with
    | none => exact continuous_const
    | some a => exact continuous_apply a
  have hclosed : IsClosed {x : α → ℝ | ∀ t ∈ Ioo q q', Option.elim' t x ∈ F} := by
    have heq : {x : α → ℝ | ∀ t ∈ Ioo q q', Option.elim' t x ∈ F} =
        ⋂ t ∈ Ioo q q', (fun x : α → ℝ ↦ Option.elim' t x) ⁻¹' F := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [heq]
    exact isClosed_biInter fun t _ ↦ hF.preimage (hcont t)
  refine ⟨hclosed, hclosed.isNowhereDense_iff.2 ?_⟩
  -- an open set `O ⊆ E` gives the open set `{w | w ∘ some ∈ O, q < w none < q'} ⊆ F`
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  have hsome : Continuous fun w : Option α → ℝ ↦ w ∘ some :=
    continuous_pi fun a ↦ continuous_apply (some a)
  have hO' : IsOpen ((fun w : Option α → ℝ ↦ w ∘ some) ⁻¹'
      interior {x : α → ℝ | ∀ t ∈ Ioo q q', Option.elim' t x ∈ F} ∩
      {w | q < w none} ∩ {w | w none < q'}) :=
    ((isOpen_interior.preimage hsome).inter
      (isOpen_lt continuous_const (continuous_apply none))).inter
        (isOpen_lt (continuous_apply none) continuous_const)
  have hsub : (fun w : Option α → ℝ ↦ w ∘ some) ⁻¹'
      interior {x : α → ℝ | ∀ t ∈ Ioo q q', Option.elim' t x ∈ F} ∩
      {w | q < w none} ∩ {w | w none < q'} ⊆ F := by
    rintro w ⟨⟨hwO, hq⟩, hq'⟩
    have hwO' : w ∘ some ∈ interior {x : α → ℝ | ∀ t ∈ Ioo q q', Option.elim' t x ∈ F} := hwO
    have hw := interior_subset hwO' (w none) ⟨hq, hq'⟩
    have helim : Option.elim' (w none) (w ∘ some) = w := by
      funext o
      cases o <;> rfl
    rwa [helim] at hw
  have hx' : Option.elim' ((q + q') / 2) x ∈ (fun w : Option α → ℝ ↦ w ∘ some) ⁻¹'
      interior {x : α → ℝ | ∀ t ∈ Ioo q q', Option.elim' t x ∈ F} ∩
      {w | q < w none} ∩ {w | w none < q'} :=
    ⟨⟨hx, (by linarith : q < (q + q') / 2)⟩, (by linarith : (q + q') / 2 < q')⟩
  have hmem := interior_maximal hsub hO' hx'
  rw [hint] at hmem
  exact hmem

omit [Finite α] in
/-- Lemma `lem:ku` (Kuratowski–Ulam for `F_σ` sets, [FHW, Fact 2.1]): if `A = ⋃ n, F n` with
`F n` closed has empty interior, then the set of `x` whose fibre `A_x` has nonempty interior is
meagre. -/
theorem isMeagre_setOf_interior_fibre_nonempty {A : Set (Option α → ℝ)}
    (F : ℕ → Set (Option α → ℝ)) (hF : ∀ n, IsClosed (F n)) (hA : A = ⋃ n, F n)
    (hint : interior A = ∅) :
    IsMeagre {x : α → ℝ | (interior {t : ℝ | Option.elim' t x ∈ A}).Nonempty} := by
  have hcont : ∀ x : α → ℝ, Continuous fun t : ℝ ↦ (Option.elim' t x : Option α → ℝ) := by
    intro x
    refine continuous_pi fun o ↦ ?_
    cases o with
    | none => exact continuous_id
    | some a => exact continuous_const
  have hFint : ∀ n, interior (F n) = ∅ := fun n ↦ by
    apply subset_empty_iff.1
    rw [← hint]
    exact interior_mono (by rw [hA]; exact subset_iUnion F n)
  -- `M` lies in a countable union of nowhere dense sets
  refine IsMeagre.mono ?_ (isMeagre_iUnion fun n ↦ isMeagre_iUnion fun q : ℚ ↦
    isMeagre_iUnion fun q' : ℚ ↦ isMeagre_iUnion fun h : (q : ℝ) < q' ↦
      (isNowhereDense_setOf_forall_mem_Ioo (hF n) (hFint n) h).2.isMeagre)
  rintro x ⟨t₀, ht₀⟩
  -- Baire in `ℝ`: the closed sets `(int A_x)ᶜ` and `(F n)_x` cover `ℝ`
  let f : Option ℕ → Set ℝ := Option.elim' (interior {t | Option.elim' t x ∈ A})ᶜ
    fun n ↦ {t | Option.elim' t x ∈ F n}
  have hfc : ∀ i, IsClosed (f i) := by
    rintro (_ | n)
    · exact isOpen_interior.isClosed_compl
    · exact (hF n).preimage (hcont x)
  have hfU : ⋃ i, f i = univ := by
    refine eq_univ_of_forall fun t ↦ ?_
    by_cases ht : t ∈ interior {t | Option.elim' t x ∈ A}
    · have htA : Option.elim' t x ∈ A := (interior_subset ht : t ∈ {t | Option.elim' t x ∈ A})
      rw [hA] at htA
      obtain ⟨n, hn⟩ := mem_iUnion.1 htA
      exact mem_iUnion.2 ⟨some n, hn⟩
    · exact mem_iUnion.2 ⟨none, ht⟩
  obtain ⟨t, htA, ht⟩ := (dense_iUnion_interior_of_closed hfc hfU).inter_open_nonempty _
    isOpen_interior ⟨t₀, ht₀⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 ht
  cases i with
  | none => exact absurd htA (interior_subset hi)
  | some n =>
    -- `(F n)_x` contains an interval with rational endpoints
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior t hi
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - ε < t by linarith)
    obtain ⟨q', hq1', hq2'⟩ := exists_rat_btwn (show t < t + ε by linarith)
    refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨q', mem_iUnion.2
      ⟨hq2.trans hq1', fun s hs ↦ (interior_subset (hball ?_) : s ∈ f (some n))⟩⟩⟩⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Lemma `lem:baire-open`: in a nonempty open set `V`, there is a point lying in each of
countably many open sets `O j` whose closures contain `V`, and outside a given meagre set. -/
theorem exists_mem_iInter_not_mem_of_isMeagre {V : Set (α → ℝ)} (hV : IsOpen V)
    (hV_ne : V.Nonempty) {J : Type*} [Countable J] (O : J → Set (α → ℝ))
    (hO : ∀ j, IsOpen (O j)) (hVO : ∀ j, V ⊆ closure (O j)) {M : Set (α → ℝ)}
    (hM : IsMeagre M) : ∃ x ∈ V, (∀ j, x ∈ O j) ∧ x ∉ M := by
  -- `G j = O j ∪ (closure V)ᶜ` is open and dense
  have hGo : ∀ j, IsOpen (O j ∪ (closure V)ᶜ) := fun j ↦
    (hO j).union isClosed_closure.isOpen_compl
  have hGd : ∀ j, Dense (O j ∪ (closure V)ᶜ) := by
    intro j
    refine dense_iff_inter_open.2 fun W hW hWne ↦ ?_
    by_cases hWV : (W ∩ V).Nonempty
    · obtain ⟨y, hyW, hyV⟩ := hWV
      obtain ⟨z, hzW, hzO⟩ := mem_closure_iff.1 (hVO j hyV) W hW hyW
      exact ⟨z, hzW, Or.inl hzO⟩
    · obtain ⟨w, hw⟩ := hWne
      refine ⟨w, hw, Or.inr fun hwV ↦ ?_⟩
      obtain ⟨y, hyW, hyV⟩ := mem_closure_iff.1 hwV W hW hw
      exact hWV ⟨y, hyW, hyV⟩
  have hres : Mᶜ ∩ ⋂ j, (O j ∪ (closure V)ᶜ) ∈ residual (α → ℝ) :=
    Filter.inter_mem hM (countable_iInter_mem.2 fun j ↦ residual_of_dense_open (hGo j) (hGd j))
  obtain ⟨x, hxV, hxM, hxG⟩ := (dense_of_mem_residual hres).inter_open_nonempty V hV hV_ne
  refine ⟨x, hxV, fun j ↦ ?_, hxM⟩
  rcases mem_iInter.1 hxG j with h | h
  · exact h
  · exact absurd (subset_closure hxV) h

end FHW
