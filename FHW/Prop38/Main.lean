import FHW.Prop38.Construction
import FHW.Prop38.DecodingDef
import Mathlib

/-!
# Proof of Proposition 3.8

Blueprint chapter `chap:main` (`blueprint/src/chapters/prop38-main.tex`).
-/

namespace FHW

open Set

variable {S : DefStructure} {U D : Set ℝ} {prec : ℝ → ℝ → Prop} {g : ℝ → ℝ → ℝ → ℝ → ℝ}

namespace Hyp

/-- Theorem `thm:subsets`: every subset of `D^ι` is definable. -/
theorem def_of_subset_pi (h : Hyp S U D prec g) {ι : Type} [Finite ι] {A : Set (ι → ℝ)}
    (hA : A ⊆ univ.pi fun _ ↦ D) : S.Def A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact S.def_empty
  · obtain ⟨δ, γ, c, hc⟩ := h.exists_codedSet_eq hne hA
    rw [← hc]
    exact h.def_codedSet δ γ c

/-- Lemma `lem:box`: boxes with corners in `D`. -/
theorem exists_box (h : Hyp S U D prec g) {ι : Type} [Finite ι] {W : Set (ι → ℝ)}
    (hW : IsOpen W) (hWU : W ⊆ univ.pi fun _ ↦ U) {x : ι → ℝ} (hx : x ∈ W) :
    ∃ p q : ι → ℝ, (∀ j, p j ∈ D ∧ q j ∈ D ∧ p j < x j ∧ x j < q j) ∧
      ∀ z : ι → ℝ, (∀ j, p j < z j ∧ z j < q j) → z ∈ W := by
  obtain ⟨ε, hε, hball⟩ := exists_forall_abs_sub_lt_subset hW hx
  -- every `τ` with `|τ - x j| < ε` lies in `U`: change the `j`-th coordinate of `x` to `τ`
  have hU : ∀ j, ∀ τ, |τ - x j| < ε → τ ∈ U := by
    classical
    intro j τ hτ
    have hmem : Function.update x j τ ∈ W := hball _ fun k ↦ by
      rcases eq_or_ne k j with rfl | hkj
      · simpa using hτ
      · simpa [Function.update_of_ne hkj] using hε
    simpa using hWU hmem j (mem_univ j)
  have hp : ∀ j, ∃ p ∈ D, x j - ε < p ∧ p < x j := by
    intro j
    obtain ⟨p, hp, hpD⟩ := h.dense (x j - ε) (x j) (by linarith) fun τ hτ ↦
      hU j τ (abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    exact ⟨p, hpD, hp.1, hp.2⟩
  have hq : ∀ j, ∃ q ∈ D, x j < q ∧ q < x j + ε := by
    intro j
    obtain ⟨q, hq, hqD⟩ := h.dense (x j) (x j + ε) (by linarith) fun τ hτ ↦
      hU j τ (abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    exact ⟨q, hqD, hq.1, hq.2⟩
  choose p hpD hp1 hp2 using hp
  choose q hqD hq1 hq2 using hq
  refine ⟨p, q, fun j ↦ ⟨hpD j, hqD j, hp2 j, hq1 j⟩, fun z hz ↦ hball z fun j ↦ ?_⟩
  rw [abs_lt]
  constructor <;> linarith [(hz j).1, (hz j).2, hp1 j, hq2 j]

/-- Theorem `thm:open`: every open subset of `U^ι` is definable. -/
theorem def_of_isOpen (h : Hyp S U D prec g) {ι : Type} [Finite ι] {W : Set (ι → ℝ)}
    (hW : IsOpen W) (hWU : W ⊆ univ.pi fun _ ↦ U) : S.Def W := by
  -- `B ⊆ D^(ι ⊕ ι)`: pairs of corners `(p, q)` in `D` whose open box lies in `W`
  have hB : S.DefPred fun r : ι ⊕ ι → ℝ ↦ (∀ k, r k ∈ D) ∧
      ∀ w : ι → ℝ, (∀ j, r (Sum.inl j) < w j ∧ w j < r (Sum.inr j)) → w ∈ W :=
    h.def_of_subset_pi fun r hr k _ ↦ hr.1 k
  -- coordinates of `ι ⊕ (ι ⊕ ι)`: `inl j` is `w j`, `inr (inl j)` is `p j`, `inr (inr j)` is `q j`
  have h1 := (DefStructure.DefPred.reindex (Sum.inr : ι ⊕ ι → ι ⊕ (ι ⊕ ι)) hB).and
    (DefStructure.DefPred.forall_finite fun j ↦
      (DefStructure.DefPred.lt (α := ι ⊕ (ι ⊕ ι)) (Sum.inr (Sum.inl j)) (Sum.inl j)).and
        (DefStructure.DefPred.lt (α := ι ⊕ (ι ⊕ ι)) (Sum.inl j) (Sum.inr (Sum.inr j))))
  have hW' : S.Def {w : ι → ℝ | ∃ r : ι ⊕ ι → ℝ, ((∀ k, r k ∈ D) ∧ ∀ w' : ι → ℝ,
      (∀ j, r (Sum.inl j) < w' j ∧ w' j < r (Sum.inr j)) → w' ∈ W) ∧
      ∀ j, r (Sum.inl j) < w j ∧ w j < r (Sum.inr j)} :=
    (DefStructure.DefPred.exists_sum h1).of_iff fun _ ↦ Iff.rfl
  convert hW' using 1
  ext w
  constructor
  · intro hw
    obtain ⟨p, q, hpq, hbox⟩ := h.exists_box hW hWU hw
    refine ⟨Sum.elim p q, ⟨fun k ↦ ?_, fun w' hw' ↦ hbox w' hw'⟩,
      fun j ↦ ⟨(hpq j).2.2.1, (hpq j).2.2.2⟩⟩
    rcases k with j | j
    · exact (hpq j).1
    · exact (hpq j).2.1
  · rintro ⟨r, ⟨-, hr⟩, hw⟩
    exact hr w hw

end Hyp

/-- Theorem `thm:main` (Proposition 3.8 of Fornasiero–Hieronymi–Walsberg): under `Hyp`, for every
finite type `ι` (e.g. `Fin n`), every subset of `D^ι` and every open subset of `U^ι` is
definable. -/
theorem prop_3_8 (h : Hyp S U D prec g) :
    (∀ (ι : Type) [Finite ι] (A : Set (ι → ℝ)), A ⊆ univ.pi (fun _ ↦ D) → S.Def A) ∧
      ∀ (ι : Type) [Finite ι] (W : Set (ι → ℝ)), IsOpen W → W ⊆ univ.pi (fun _ ↦ U) →
        S.Def W :=
  ⟨fun _ _ _ hA ↦ h.def_of_subset_pi hA, fun _ _ _ hW hWU ↦ h.def_of_isOpen hW hWU⟩

end FHW
