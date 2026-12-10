import FHW.Analysis.RealFacts
import FHW.Prop38.Hyp
import Mathlib

/-!
# Consequences of density

Blueprint chapter `chap:density` (`blueprint/src/chapters/prop38-density.tex`).
-/

namespace FHW

open Set

variable {S : DefStructure} {U D : Set ℝ} {prec : ℝ → ℝ → Prop} {g : ℝ → ℝ → ℝ → ℝ → ℝ}

namespace Hyp

/-- Lemma `lem:U-interval` (1). -/
theorem Icc_subset_U (h : Hyp S U D prec g) {p q : ℝ} (hp : p ∈ U) (hq : q ∈ U) :
    Icc p q ⊆ U :=
  h.ordConnected_U.out hp hq

/-- Lemma `lem:U-interval` (2). -/
theorem exists_Icc_subset_U (h : Hyp S U D prec g) : ∃ u v, u < v ∧ Icc u v ⊆ U := by
  obtain ⟨u, hu⟩ := h.nonempty_U
  obtain ⟨t, hut, ht⟩ := exists_Icc_subset_of_isOpen h.isOpen_U hu
  exact ⟨u, t, hut, ht⟩

/-- Lemma `lem:dense-avoid`. -/
theorem exists_mem_D_Ioo_not_mem (h : Hyp S U D prec g) {a b : ℝ} (hab : a < b)
    (hU : Ioo a b ⊆ U) {F : Set ℝ} (hF : F.Finite) : ∃ x ∈ D ∩ Ioo a b, x ∉ F := by
  obtain ⟨w, haw, hwb, hFw⟩ := exists_gap hF hab
  obtain ⟨x, hx, hxD⟩ := h.dense a w haw ((Ioo_subset_Ioo_right hwb).trans hU)
  refine ⟨x, ⟨hxD, hx.1, hx.2.trans_le hwb⟩, fun hxF ↦ ?_⟩
  have hx' : x ∈ F ∩ Ioo a w := ⟨hxF, hx⟩
  rw [hFw] at hx'
  exact hx'

/-- Lemma `lem:dense-above`. -/
theorem exists_mem_D_Ioo_prec (h : Hyp S U D prec g) {a b : ℝ} (hab : a < b) (hU : Ioo a b ⊆ U)
    {e : ℝ} (he : e ∈ D) : ∃ x ∈ D ∩ Ioo a b, prec e x := by
  obtain ⟨x, ⟨hxD, hx⟩, hxF⟩ := h.exists_mem_D_Ioo_not_mem hab hU (h.omega.initSeg_finite e)
  exact ⟨x, ⟨hxD, hx⟩, h.omega.lt_of_not_preceq hxD he hxF⟩

/-- Lemma `lem:dense-two`. -/
theorem exists_two_mem_D_Ioo (h : Hyp S U D prec g) {a b : ℝ} (hab : a < b) (hU : Ioo a b ⊆ U) :
    ∃ x x', x < x' ∧ x ∈ D ∩ Ioo a b ∧ x' ∈ D ∩ Ioo a b := by
  obtain ⟨x, hx, hxD⟩ := h.dense a b hab hU
  obtain ⟨x', hx', hx'D⟩ := h.dense x b hx.2 ((Ioo_subset_Ioo_left hx.1.le).trans hU)
  exact ⟨x, x', hx'.1, ⟨hxD, hx⟩, hx'D, hx.1.trans hx'.1, hx'.2⟩

/-- Lemma `lem:dense-min`. -/
theorem exists_min_mem_D_Ioo (h : Hyp S U D prec g) {a b : ℝ} (hab : a < b) (hU : Ioo a b ⊆ U) :
    ∃ d' ∈ D ∩ Ioo a b, ∀ e ∈ D ∩ Ioo a b, Preceq D prec d' e := by
  obtain ⟨x, hx, hxD⟩ := h.dense a b hab hU
  exact h.omega.exists_min inter_subset_left ⟨x, hxD, hx⟩

/-- Lemma `lem:coding-interval`. -/
theorem exists_coding_interval (h : Hyp S U D prec g) {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U)
    (hab : a < b) {d e : ℝ} (hed : Preceq D prec e d) :
    ∃ κ μ, κ < μ ∧ a ≤ κ ∧ μ ≤ b ∧ ∀ c ∈ Ioo κ μ, g c a b d = e := by
  obtain ⟨κ, μ, hκμ, hsub⟩ :=
    exists_Ioo_subset_of_interior_nonempty (h.interior_nonempty a ha b hb hab d e hed)
  have hsub' : Ioo κ μ ⊆ Ioo a b := hsub.trans inter_subset_right
  rw [Ioo_subset_Ioo_iff hκμ] at hsub'
  exact ⟨κ, μ, hκμ, hsub'.1, hsub'.2, fun c hc ↦ (hsub hc).1⟩

end Hyp

end FHW
