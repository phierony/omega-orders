import FHW.DSigma.Basic
import FHW.SBCT.OneDim
import FHW.Topology.KuratowskiUlam

/-!
# Proof of the Strong Baire Category Theorem

Blueprint chapter `chap:sbct-proof` (`blueprint/src/chapters/sbct-main.tex`), following the proof
of Theorem 4.1 of Fornasiero–Hieronymi–Walsberg.

For a finite type `α`, the statement `P(α)` of the blueprint is written out:
`∀ A : Set (α → ℝ), S.IsDSigma A → (interior A).Nonempty ∨ IsNowhereDense A`.
-/

namespace FHW

open Set

/-- `w = snoc(w ∘ some, w none)`. -/
private theorem elim'_eta {α : Type} (w : Option α → ℝ) :
    Option.elim' (w none) (w ∘ some) = w := by
  funext o
  cases o <;> rfl

/-- `w ∈ Q(snoc(a₀, a₁), snoc(b₀, b₁))` iff `w none ∈ (a₁, b₁)` and `w ∘ some ∈ Q(a₀, b₀)`. -/
private theorem mem_box_option {α : Type} {a₀ b₀ : α → ℝ} {a₁ b₁ : ℝ} (w : Option α → ℝ) :
    w ∈ (univ.pi fun o ↦ Ioo (Option.elim' a₁ a₀ o) (Option.elim' b₁ b₀ o)) ↔
      w none ∈ Ioo a₁ b₁ ∧ w ∘ some ∈ univ.pi fun i ↦ Ioo (a₀ i) (b₀ i) := by
  constructor
  · intro h
    exact ⟨h none (mem_univ _), fun i _ ↦ h (some i) (mem_univ _)⟩
  · rintro ⟨h1, h2⟩ o -
    cases o with
    | none => exact h1
    | some i => exact h2 i (mem_univ _)

/-- `x ↦ x ∘ e.symm` as a homeomorphism `ℝ^α ≃ₜ ℝ^β`. -/
private def compHomeomorph {α β : Type} (e : α ≃ β) : (α → ℝ) ≃ₜ (β → ℝ) where
  toFun x := x ∘ e.symm
  invFun y := y ∘ e
  left_inv x := by
    funext a
    simp
  right_inv y := by
    funext b
    simp
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
  continuous_invFun := continuous_pi fun _ ↦ continuous_apply _

namespace DefStructure

variable {S : DefStructure}

/-- Theorem `thm:sbct-one` (1) (FHW, Corollary 3.6): a `D_Σ` subset of `ℝ` with empty interior is
nowhere dense. -/
theorem isNowhereDense_of_isDSigmaReal (hS : S.ExpandsAdd) (hND : S.NoDenseOmega) {E : Set ℝ}
    (hE : S.IsDSigmaReal E) (hint : interior E = ∅) : IsNowhereDense E := by
  obtain ⟨X, hXdef, hmono, hcpt, rfl⟩ := hE
  refine isNowhereDense_iUnion₂ hS hND hXdef hmono fun r hr s hs ↦ ?_
  -- `X r s ⊆ E` is closed with empty interior
  refine (hcpt hr hs).isClosed.isNowhereDense_iff.2 (eq_empty_of_subset (interior_mono ?_) hint)
  exact subset_iUnion₂_of_subset r hr (subset_iUnion₂_of_subset s hs subset_rfl)

/-- Theorem `thm:sbct-one` (2): a `D_Σ` subset of `ℝ` that is dense in an interval `(a, b)`,
`a < b`, has nonempty interior. -/
theorem interior_nonempty_of_isDSigmaReal (hS : S.ExpandsAdd) (hND : S.NoDenseOmega)
    {E : Set ℝ} (hE : S.IsDSigmaReal E) {a b : ℝ} (hab : a < b) (h : Ioo a b ⊆ closure E) :
    (interior E).Nonempty := by
  by_contra hne
  have hnd : interior (closure E) = ∅ :=
    isNowhereDense_of_isDSigmaReal hS hND hE (not_nonempty_iff_eq_empty.1 hne)
  have h' := interior_maximal h isOpen_Ioo
  rw [hnd] at h'
  exact h' (show (a + b) / 2 ∈ Ioo a b from ⟨by linarith, by linarith⟩)

/-- Lemma `lem:sbct-empty`: with no coordinates, every set has nonempty interior or is nowhere
dense. -/
theorem sbct_of_isEmpty {α : Type*} [IsEmpty α] (A : Set (α → ℝ)) :
    (interior A).Nonempty ∨ IsNowhereDense A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · right
    simp [IsNowhereDense]
  · left
    have hA : A = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
    rw [hA, interior_univ]
    exact univ_nonempty

/-- Lemma `lem:sbct-dense-of`: if `P(α)` holds, `A ⊆ ℝ^α` is `D_Σ` and dense in the open set
`W`, then the interior of `A` is dense in `W`. -/
theorem subset_closure_interior_of_sbct (hS : S.ExpandsAdd) {α : Type} [Finite α]
    (hP : ∀ A : Set (α → ℝ), S.IsDSigma A → (interior A).Nonempty ∨ IsNowhereDense A)
    {A W : Set (α → ℝ)} (hA : S.IsDSigma A) (hW : IsOpen W) (hWA : W ⊆ closure A) :
    W ⊆ closure (interior A) := by
  intro x hxW
  refine mem_closure_iff.2 fun N hN hxN ↦ ?_
  -- a box `Q ∋ x` inside `W ∩ N`
  obtain ⟨ε, hε, hball⟩ := exists_forall_abs_sub_lt_subset (hW.inter hN) ⟨hxW, hxN⟩
  have hQo : IsOpen (univ.pi fun i ↦ Ioo (x i - ε) (x i + ε)) :=
    isOpen_set_pi finite_univ fun i _ ↦ isOpen_Ioo
  have hQ : (univ.pi fun i ↦ Ioo (x i - ε) (x i + ε)) ⊆ W ∩ N := fun z hz ↦
    hball z fun j ↦ abs_sub_lt_iff.2
      ⟨by linarith [(mem_univ_pi.1 hz j).2], by linarith [(mem_univ_pi.1 hz j).1]⟩
  have hxQ : x ∈ univ.pi fun i ↦ Ioo (x i - ε) (x i + ε) :=
    mem_univ_pi.2 fun i ↦ ⟨by linarith, by linarith⟩
  have hAQ : S.IsDSigma (A ∩ univ.pi fun i ↦ Ioo (x i - ε) (x i + ε)) := hA.inter_box hS _ _
  rcases hP _ hAQ with ⟨y, hy⟩ | hnd
  · exact ⟨y, (hQ (interior_subset (interior_mono inter_subset_right hy))).2,
      interior_mono inter_subset_left hy⟩
  · -- `Q ⊆ closure (A ∩ Q)`, so `A ∩ Q` is not nowhere dense
    have hsub : (univ.pi fun i ↦ Ioo (x i - ε) (x i + ε)) ⊆
        closure (A ∩ univ.pi fun i ↦ Ioo (x i - ε) (x i + ε)) := fun z hz ↦ by
      have h := hQo.inter_closure ⟨hz, hWA (hQ hz).1⟩
      rwa [inter_comm] at h
    have hnd' : interior (closure (A ∩ univ.pi fun i ↦ Ioo (x i - ε) (x i + ε))) = ∅ := hnd
    have h := interior_maximal hsub hQo hxQ
    rw [hnd'] at h
    exact h.elim

/-- Lemma `lem:sbct-step`: `P(α)` implies `P(Option α)`. -/
theorem sbct_option (hS : S.ExpandsAdd) (hND : S.NoDenseOmega) {α : Type} [Finite α]
    (h : ∀ A : Set (α → ℝ), S.IsDSigma A → (interior A).Nonempty ∨ IsNowhereDense A) :
    ∀ A : Set (Option α → ℝ), S.IsDSigma A → (interior A).Nonempty ∨ IsNowhereDense A := by
  intro A hA
  by_cases hnd : IsNowhereDense A
  · exact Or.inr hnd
  left
  -- 1. a box `U = Q(snoc(a₀, a₁), snoc(b₀, b₁)) ⊆ closure A`; `V = Q(a₀, b₀)`, `I = (a₁, b₁)`
  obtain ⟨a, b, hab, hU⟩ := exists_box_subset_closure hnd
  obtain ⟨a₀, a₁, rfl⟩ : ∃ (a₀ : α → ℝ) (a₁ : ℝ), Option.elim' a₁ a₀ = a :=
    ⟨a ∘ some, a none, elim'_eta a⟩
  obtain ⟨b₀, b₁, rfl⟩ : ∃ (b₀ : α → ℝ) (b₁ : ℝ), Option.elim' b₁ b₀ = b :=
    ⟨b ∘ some, b none, elim'_eta b⟩
  have hab₀ : ∀ i, a₀ i < b₀ i := fun i ↦ hab (some i)
  have hab₁ : a₁ < b₁ := hab none
  have hVo : IsOpen (univ.pi fun i ↦ Ioo (a₀ i) (b₀ i)) :=
    isOpen_set_pi finite_univ fun i _ ↦ isOpen_Ioo
  have hVne : (univ.pi fun i ↦ Ioo (a₀ i) (b₀ i)).Nonempty :=
    ⟨fun i ↦ (a₀ i + b₀ i) / 2, mem_univ_pi.2 fun i ↦
      ⟨by linarith [hab₀ i], by linarith [hab₀ i]⟩⟩
  -- `A' = A ∩ U` is `D_Σ`
  have hA' := hA.inter_box hS (Option.elim' a₁ a₀) (Option.elim' b₁ b₀)
  -- 2. the projections `C q q' = π(A ∩ Q(snoc(a₀, q), snoc(b₀, q')))`
  obtain ⟨C, hC⟩ : ∃ C : ℝ → ℝ → Set (α → ℝ), ∀ q q', C q q' = {x | ∃ t, Option.elim' t x ∈
      A ∩ univ.pi fun o ↦ Ioo (Option.elim' q a₀ o) (Option.elim' q' b₀ o)} :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hCdef : ∀ q q', S.IsDSigma (C q q') := fun q q' ↦ by
    rw [hC]
    exact (hA.inter_box hS _ _).proj
  -- `C q q'` is dense in `V` if `q < q'` and `(q, q') ⊆ I`
  have hVC : ∀ q q' : ℝ, q < q' → Ioo q q' ⊆ Ioo a₁ b₁ →
      (univ.pi fun i ↦ Ioo (a₀ i) (b₀ i)) ⊆ closure (C q q') := by
    intro q q' hqq' hqI x hx
    rw [hC]
    refine mem_closure_iff.2 fun N hN hxN ↦ ?_
    -- `G = {w | w ∘ some ∈ N ∩ V, w none ∈ (q, q')}` is open and contains `snoc(x, (q + q') / 2)`
    have hsome : Continuous fun w : Option α → ℝ ↦ w ∘ some :=
      continuous_pi fun i ↦ continuous_apply (some i)
    have hGo : IsOpen ((fun w : Option α → ℝ ↦ w ∘ some) ⁻¹'
        (N ∩ univ.pi fun i ↦ Ioo (a₀ i) (b₀ i)) ∩ {w | w none ∈ Ioo q q'}) :=
      ((hN.inter hVo).preimage hsome).inter (isOpen_Ioo.preimage (continuous_apply none))
    have hx₀ : Option.elim' ((q + q') / 2) x ∈ (fun w : Option α → ℝ ↦ w ∘ some) ⁻¹'
        (N ∩ univ.pi fun i ↦ Ioo (a₀ i) (b₀ i)) ∩ {w | w none ∈ Ioo q q'} :=
      ⟨⟨hxN, hx⟩, show q < (q + q') / 2 by linarith, show (q + q') / 2 < q' by linarith⟩
    have hGU : ∀ w ∈ (fun w : Option α → ℝ ↦ w ∘ some) ⁻¹'
        (N ∩ univ.pi fun i ↦ Ioo (a₀ i) (b₀ i)) ∩ {w | w none ∈ Ioo q q'},
        w ∈ univ.pi fun o ↦ Ioo (Option.elim' a₁ a₀ o) (Option.elim' b₁ b₀ o) :=
      fun w hw ↦ (mem_box_option w).2 ⟨hqI hw.2, hw.1.2⟩
    -- `G ⊆ U ⊆ closure A`, so `G` meets `A`
    obtain ⟨w, hwG, hwA⟩ := mem_closure_iff.1 (hU (hGU _ hx₀)) _ hGo hx₀
    refine ⟨w ∘ some, hwG.1.1, w none, ?_⟩
    rw [elim'_eta w]
    exact ⟨hwA, (mem_box_option w).2 ⟨hwG.2, hwG.1.2⟩⟩
  -- 3, 4. otherwise, by Kuratowski–Ulam and Baire, some fibre `A'_x` would be dense in `I` but
  -- have empty interior
  by_contra hint
  obtain ⟨X, hX⟩ := id hA'
  obtain ⟨hXeq, hXcl⟩ := IsDSigma.eq_iUnion_closed hX
  have hM := isMeagre_setOf_interior_fibre_nonempty _ hXcl hXeq
    (eq_empty_of_subset (interior_mono inter_subset_left) (not_nonempty_iff_eq_empty.1 hint))
  obtain ⟨x, -, hxO, hxM⟩ := exists_mem_iInter_not_mem_of_isMeagre hVo hVne
    (fun j : {p : ℚ × ℚ // (p.1 : ℝ) < p.2 ∧ Ioo (p.1 : ℝ) p.2 ⊆ Ioo a₁ b₁} ↦
      interior (C j.1.1 j.1.2))
    (fun _ ↦ isOpen_interior)
    (fun j ↦ subset_closure_interior_of_sbct hS h (hCdef _ _) hVo (hVC _ _ j.2.1 j.2.2)) hM
  apply hxM
  -- the fibre `A'_x` is dense in `I`
  refine interior_nonempty_of_isDSigmaReal hS hND (hA'.fibre x) hab₁
    (Ioo_subset_closure_of_forall_Ioo hab₁ fun c d hcd hsub ↦ ?_).1
  obtain ⟨q, hcq, hqd⟩ := exists_rat_btwn hcd
  obtain ⟨q', hqq', hq'd⟩ := exists_rat_btwn hqd
  have hj : (q : ℝ) < q' ∧ Ioo (q : ℝ) q' ⊆ Ioo a₁ b₁ :=
    ⟨hqq', (Ioo_subset_Ioo hcq.le hq'd.le).trans hsub⟩
  have hxC : x ∈ C q q' := interior_subset (hxO ⟨(q, q'), hj⟩)
  rw [hC] at hxC
  obtain ⟨t, htA, htU⟩ := hxC
  obtain ⟨ht, hxV⟩ := (mem_box_option _).1 htU
  exact ⟨t, ⟨htA, (mem_box_option _).2 ⟨hj.2 ht, hxV⟩⟩, hcq.trans ht.1, ht.2.trans hq'd⟩

/-- `P(α)` transfers along `e : α ≃ β` (proof of `thm:sbct`). -/
private theorem sbct_of_equiv {α β : Type} [Finite α] [Finite β] (e : α ≃ β)
    (h : ∀ A : Set (α → ℝ), S.IsDSigma A → (interior A).Nonempty ∨ IsNowhereDense A) :
    ∀ A : Set (β → ℝ), S.IsDSigma A → (interior A).Nonempty ∨ IsNowhereDense A := by
  intro A hA
  have hpre : {x : α → ℝ | x ∘ e.symm ∈ A} = compHomeomorph e ⁻¹' A := rfl
  rcases h _ (hA.comp_equiv e) with hint | hnd
  · rw [hpre, ← Homeomorph.preimage_interior] at hint
    obtain ⟨x, hx⟩ := hint
    exact Or.inl ⟨_, hx⟩
  · right
    have hnd' : interior (closure (compHomeomorph e ⁻¹' A)) = ∅ := hnd
    rw [← Homeomorph.preimage_closure, ← Homeomorph.preimage_interior] at hnd'
    refine eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_
    have hy' : (compHomeomorph e).symm y ∈ compHomeomorph e ⁻¹' interior (closure A) := by
      rw [mem_preimage, Homeomorph.apply_symm_apply]
      exact hy
    rw [hnd'] at hy'
    exact hy'

/-- Theorem `thm:sbct` (Strong Baire Category Theorem; FHW, Theorem 4.1): if `S` expands
`(ℝ, <, +)` and `NoDense(S)` holds, then every `D_Σ` set has nonempty interior or is nowhere
dense. -/
theorem sbct (hS : S.ExpandsAdd) (hND : S.NoDenseOmega) {α : Type} [Finite α]
    {A : Set (α → ℝ)} (hA : S.IsDSigma A) : (interior A).Nonempty ∨ IsNowhereDense A := by
  -- induction over finite types; the statement carries `Finite β` for the transport step
  refine Finite.induction_empty_option
    (P := fun β : Type ↦ Finite β → ∀ A : Set (β → ℝ), S.IsDSigma A →
      (interior A).Nonempty ∨ IsNowhereDense A) ?_ ?_ ?_ α inferInstance A hA
  · intro β γ e ih _
    have : Finite β := Finite.of_equiv γ e.symm
    exact sbct_of_equiv e (ih this)
  · intro _ A _
    exact sbct_of_isEmpty A
  · intro β _ ih _
    exact sbct_option hS hND (ih inferInstance)

/-- Theorem `thm:sbct-dense`: under the hypotheses of `sbct`, if `A` is dense in the open set
`W`, then the interior of `A` is dense in `W`. -/
theorem sbct_dense (hS : S.ExpandsAdd) (hND : S.NoDenseOmega) {α : Type} [Finite α]
    {A W : Set (α → ℝ)} (hA : S.IsDSigma A) (hW : IsOpen W) (hWA : W ⊆ closure A) :
    W ⊆ closure (interior A) :=
  subset_closure_interior_of_sbct hS (fun _ hB ↦ sbct hS hND hB) hA hW hWA

end DefStructure

end FHW
