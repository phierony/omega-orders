import FHW.Definability.Families
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# `D_Σ` sets

Blueprint chapter `chap:dsigma` (`blueprint/src/chapters/dsigma.tex`).

Boxes `Q(a, b)` are written `univ.pi fun i ↦ Ioo (a i) (b i)`, fibres `A_x` are
`{t | Option.elim' t x ∈ A}` and projections `π(A)` are `{x | ∃ t, Option.elim' t x ∈ A}`.
-/

namespace FHW

open Set

/-- `X` witnesses that `A ⊆ ℝ^α` is `D_Σ` for `S` (Definition `def:dsigma`). -/
structure DefStructure.DSigmaWitness (S : DefStructure) {α : Type} (A : Set (α → ℝ))
    (X : ℝ → ℝ → Set (α → ℝ)) : Prop where
  /-- (Σ1) Each `X r s` is compact. -/
  isCompact : ∀ ⦃r s : ℝ⦄, 0 < r → 0 < s → IsCompact (X r s)
  /-- (Σ2) `X r s ⊆ X r' s'` whenever `0 < r ≤ r'` and `0 < s' ≤ s`. -/
  mono : ∀ ⦃r r' s s' : ℝ⦄, 0 < r → r ≤ r' → 0 < s' → s' ≤ s → X r s ⊆ X r' s'
  /-- (Σ3) `A` is the union of the family. -/
  eq_iUnion : A = ⋃ r > 0, ⋃ s > 0, X r s
  /-- (Σ4) The family is definable. -/
  def_family : S.Def {w : α ⊕ Fin 2 → ℝ |
    0 < w (.inr 0) ∧ 0 < w (.inr 1) ∧ w ∘ Sum.inl ∈ X (w (.inr 0)) (w (.inr 1))}

/-- `A ⊆ ℝ^α` is `D_Σ` for `S` (Definition `def:dsigma`). -/
def DefStructure.IsDSigma (S : DefStructure) {α : Type} (A : Set (α → ℝ)) : Prop :=
  ∃ X : ℝ → ℝ → Set (α → ℝ), S.DSigmaWitness A X

/-- `E ⊆ ℝ` is `D_Σ` for `S` (Definition `def:dsigma-real`): the union of a definable monotone
two-parameter family of compact sets. -/
def DefStructure.IsDSigmaReal (S : DefStructure) (E : Set ℝ) : Prop :=
  ∃ X : ℝ → ℝ → Set ℝ, S.DefFamily₂ X ∧ FamilyMonotone₂ X ∧
    (∀ ⦃r s : ℝ⦄, 0 < r → 0 < s → IsCompact (X r s)) ∧ E = ⋃ r > 0, ⋃ s > 0, X r s

/-- A finite family of positive reals has a positive lower bound. -/
private theorem exists_pos_forall_le {ι : Type} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ε > 0, ∀ i, ε ≤ f i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, isEmptyElim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

namespace DefStructure.IsDSigma

variable {S : DefStructure} {α β : Type}

/-- Lemma `lem:dsigma-fsigma`: if `X` witnesses that `A` is `D_Σ`, then `A` is the countable union
of the closed sets `X (n + 1) (1 / (n + 1))`. -/
theorem eq_iUnion_closed {A : Set (α → ℝ)} {X : ℝ → ℝ → Set (α → ℝ)}
    (hX : S.DSigmaWitness A X) :
    A = ⋃ n : ℕ, X (n + 1) (1 / (n + 1)) ∧ ∀ n : ℕ, IsClosed (X (n + 1) (1 / (n + 1))) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n ↦ by positivity
  refine ⟨?_, fun n ↦ (hX.isCompact (hpos n) (one_div_pos.2 (hpos n))).isClosed⟩
  rw [hX.eq_iUnion]
  apply Subset.antisymm
  · intro x hx
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨r, hr, s, hs, hx⟩ := hx
    obtain ⟨n, hn⟩ := exists_nat_gt (max r (1 / s))
    refine ⟨n, hX.mono hr ?_ (one_div_pos.2 (hpos n)) ?_ hx⟩
    · linarith [le_max_left r (1 / s)]
    · have h1 : 1 / s < n := lt_of_le_of_lt (le_max_right _ _) hn
      rw [div_lt_iff₀ hs] at h1
      rw [div_le_iff₀ (hpos n)]
      nlinarith
  · intro x hx
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨n, hx⟩ := hx
    exact ⟨n + 1, hpos n, 1 / (n + 1), one_div_pos.2 (hpos n), hx⟩

/-- Lemma `lem:dsigma-box`: the intersection of a `D_Σ` set with a box `Q(a, b)` is `D_Σ`. -/
theorem inter_box [Finite α] (hS : S.ExpandsAdd) {A : Set (α → ℝ)} (hA : S.IsDSigma A)
    (a b : α → ℝ) : S.IsDSigma (A ∩ univ.pi fun i ↦ Ioo (a i) (b i)) := by
  obtain ⟨X, hX⟩ := hA
  refine ⟨fun r s ↦ X r s ∩ {z | ∀ i, a i + s ≤ z i ∧ z i + s ≤ b i}, ⟨fun r s hr hs ↦ ?_,
    fun r r' s s' hr hrr hs' hss z hz ↦ ?_, ?_, ?_⟩⟩
  · -- (Σ1): a compact set intersected with a closed set
    refine (hX.isCompact hr hs).inter_right ?_
    simp only [ofPred_forall, ofPred_and]
    exact isClosed_iInter fun i ↦
      (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le ((continuous_apply i).add continuous_const) continuous_const)
  · -- (Σ2)
    exact ⟨hX.mono hr hrr hs' hss hz.1, fun i ↦
      ⟨by linarith [(hz.2 i).1], by linarith [(hz.2 i).2]⟩⟩
  · -- (Σ3)
    rw [hX.eq_iUnion]
    apply Subset.antisymm
    · rintro z ⟨hz, hzQ⟩
      simp only [mem_iUnion] at hz ⊢
      obtain ⟨r, hr, s, hs, hz⟩ := hz
      have hpos : ∀ i, 0 < min (z i - a i) (b i - z i) := fun i ↦
        lt_min (sub_pos.2 (hzQ i (mem_univ i)).1) (sub_pos.2 (hzQ i (mem_univ i)).2)
      obtain ⟨ε, hε, hεle⟩ := exists_pos_forall_le _ hpos
      refine ⟨r, hr, min s ε, lt_min hs hε,
        hX.mono hr le_rfl (lt_min hs hε) (min_le_left _ _) hz, fun i ↦ ⟨?_, ?_⟩⟩
      · linarith [min_le_right s ε, hεle i, min_le_left (z i - a i) (b i - z i)]
      · linarith [min_le_right s ε, hεle i, min_le_right (z i - a i) (b i - z i)]
    · intro z hz
      simp only [mem_iUnion] at hz
      obtain ⟨r, hr, s, hs, hzX, hzQ⟩ := hz
      refine ⟨mem_iUnion₂.2 ⟨r, hr, mem_iUnion₂.2 ⟨s, hs, hzX⟩⟩, fun i _ ↦ ⟨?_, ?_⟩⟩
      · linarith [(hzQ i).1]
      · linarith [(hzQ i).2]
  · -- (Σ4): add the linear conditions on the coordinates
    have hXdef : S.DefPred fun w : α ⊕ Fin 2 → ℝ ↦ 0 < w (.inr 0) ∧ 0 < w (.inr 1) ∧
        w ∘ Sum.inl ∈ X (w (.inr 0)) (w (.inr 1)) := hX.def_family
    have hbox : S.DefPred fun w : α ⊕ Fin 2 → ℝ ↦
        ∀ i, a i + w (.inr 1) ≤ w (.inl i) ∧ w (.inl i) + w (.inr 1) ≤ b i :=
      DefPred.forall_finite fun i ↦
        (DefPred.const_add_le hS (a i) (Sum.inr 1 : α ⊕ Fin 2) (Sum.inl i)).and
          (DefPred.add_le_const hS (Sum.inl i : α ⊕ Fin 2) (Sum.inr 1) (b i))
    exact DefPred.of_iff (hXdef.and hbox) fun w ↦
      ⟨fun ⟨⟨h0, h1, h2⟩, h3⟩ ↦ ⟨h0, h1, h2, h3⟩, fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨h0, h1, h2⟩, h3⟩⟩

/-- Lemma `lem:dsigma-proj`: the projection `π(A) ⊆ ℝ^α` of a `D_Σ` set `A ⊆ ℝ^(Option α)` is
`D_Σ`. -/
theorem proj [Finite α] {A : Set (Option α → ℝ)} (hA : S.IsDSigma A) :
    S.IsDSigma {x : α → ℝ | ∃ t : ℝ, Option.elim' t x ∈ A} := by
  obtain ⟨X, hX⟩ := hA
  have hcont : Continuous fun w : Option α → ℝ ↦ w ∘ some :=
    continuous_pi fun a ↦ continuous_apply (some a)
  have helim : ∀ w : Option α → ℝ, Option.elim' (w none) (w ∘ some) = w := fun w ↦ by
    funext o
    cases o <;> rfl
  refine ⟨fun r s ↦ (fun w ↦ w ∘ some) '' X r s, ⟨fun r s hr hs ↦ (hX.isCompact hr hs).image hcont,
    fun r r' s s' hr hrr hs' hss ↦ image_mono (hX.mono hr hrr hs' hss), ?_, ?_⟩⟩
  · -- (Σ3)
    rw [hX.eq_iUnion]
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, exists_prop]
    constructor
    · rintro ⟨t, r, hr, s, hs, ht⟩
      exact ⟨r, hr, s, hs, _, ht, rfl⟩
    · rintro ⟨r, hr, s, hs, w, hw, rfl⟩
      exact ⟨w none, r, hr, s, hs, by rwa [helim]⟩
  · -- (Σ4): an existential quantifier over the new variable
    let τ : Option α ⊕ Fin 2 → Option (α ⊕ Fin 2) :=
      Sum.elim (Option.map Sum.inl) (some ∘ Sum.inr)
    have key : ∀ (t : ℝ) (v : α ⊕ Fin 2 → ℝ),
        Option.elim' t v ∘ τ = Sum.elim (Option.elim' t (v ∘ Sum.inl)) (v ∘ Sum.inr) := by
      intro t v
      funext i
      rcases i with (_ | a) | j <;> rfl
    have hXdef : S.DefPred fun w : Option α ⊕ Fin 2 → ℝ ↦ 0 < w (.inr 0) ∧ 0 < w (.inr 1) ∧
        w ∘ Sum.inl ∈ X (w (.inr 0)) (w (.inr 1)) := hX.def_family
    refine DefPred.of_iff (hXdef.reindex τ).exists_option fun v ↦ ?_
    simp only [key, Sum.elim_comp_inl, Function.comp_apply]
    constructor
    · rintro ⟨t, h0, h1, ht⟩
      exact ⟨h0, h1, _, ht, rfl⟩
    · rintro ⟨h0, h1, w, hw, hwv⟩
      have hwv' : w ∘ some = v ∘ Sum.inl := hwv
      refine ⟨w none, h0, h1, ?_⟩
      rwa [← hwv', helim]

/-- Lemma `lem:dsigma-fibre`: the fibre `A_x ⊆ ℝ` of a `D_Σ` set `A ⊆ ℝ^(Option α)` is `D_Σ`. -/
theorem fibre [Finite α] {A : Set (Option α → ℝ)} (hA : S.IsDSigma A) (x : α → ℝ) :
    S.IsDSigmaReal {t : ℝ | Option.elim' t x ∈ A} := by
  obtain ⟨X, hX⟩ := hA
  refine ⟨fun r s ↦ {t | Option.elim' t x ∈ X r s}, ?_,
    fun r r' s s' hr hrr hs' hss t ht ↦ hX.mono hr hrr hs' hss ht, fun r s hr hs ↦ ?_, ?_⟩
  · -- definability: substitute the parameters `x`
    let σ : Option α ⊕ Fin 2 → Fin 3 ⊕ α :=
      Sum.elim (Option.elim' (Sum.inl 0) Sum.inr) ![Sum.inl 1, Sum.inl 2]
    have hXdef : S.DefPred fun w : Option α ⊕ Fin 2 → ℝ ↦ 0 < w (.inr 0) ∧ 0 < w (.inr 1) ∧
        w ∘ Sum.inl ∈ X (w (.inr 0)) (w (.inr 1)) := hX.def_family
    refine DefPred.of_iff ((hXdef.reindex σ).subst_sum x) fun y ↦ ?_
    have key : (Sum.elim y x ∘ σ) ∘ Sum.inl = Option.elim' (y 0) x := by
      funext o
      cases o <;> rfl
    change (0 < y 1 ∧ 0 < y 2 ∧ (Sum.elim y x ∘ σ) ∘ Sum.inl ∈ X (y 1) (y 2)) ↔ _
    rw [key]
    exact Iff.rfl
  · -- compactness: the image of `X r s ∩ {w | w ∘ some = x}` under `w ↦ w none`
    have heq : {t | Option.elim' t x ∈ X r s} =
        (fun w : Option α → ℝ ↦ w none) '' (X r s ∩ {w | w ∘ some = x}) := by
      ext t
      constructor
      · intro ht
        exact ⟨Option.elim' t x, ⟨ht, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hwx⟩, rfl⟩
        have hw' : Option.elim' (w none) x = w := by
          rw [← hwx]
          funext o
          cases o <;> rfl
        change Option.elim' (w none) x ∈ X r s
        rw [hw']
        exact hw
    change IsCompact {t | Option.elim' t x ∈ X r s}
    rw [heq]
    exact ((hX.isCompact hr hs).inter_right (isClosed_eq
      (continuous_pi fun a ↦ continuous_apply (some a)) continuous_const)).image
      (continuous_apply none)
  · rw [hX.eq_iUnion]
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]

/-- Lemma `lem:dsigma-equiv`: `D_Σ` sets are preserved by a change of index type
`e : α ≃ β`. -/
theorem comp_equiv [Finite α] [Finite β] (e : α ≃ β) {A : Set (β → ℝ)} (hA : S.IsDSigma A) :
    S.IsDSigma {x : α → ℝ | x ∘ e.symm ∈ A} := by
  obtain ⟨X, hX⟩ := hA
  have heq : ∀ K : Set (β → ℝ), {x : α → ℝ | x ∘ e.symm ∈ K} = (fun y : β → ℝ ↦ y ∘ e) '' K := by
    intro K
    ext x
    constructor
    · intro hx
      exact ⟨x ∘ e.symm, hx, by funext i; simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [Function.comp_def] using hy
  refine ⟨fun r s ↦ {x : α → ℝ | x ∘ e.symm ∈ X r s}, ⟨fun r s hr hs ↦ ?_,
    fun r r' s s' hr hrr hs' hss x hx ↦ hX.mono hr hrr hs' hss hx, ?_,
    S.def_reindex (Sum.map e.symm id) hX.def_family⟩⟩
  · rw [heq]
    exact (hX.isCompact hr hs).image (continuous_pi fun i ↦ continuous_apply (e i))
  · rw [hX.eq_iUnion]
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]

end DefStructure.IsDSigma

end FHW
