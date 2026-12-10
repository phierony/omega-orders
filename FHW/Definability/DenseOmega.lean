import FHW.Analysis.RealFacts
import FHW.Definability.Toolkit

/-!
# Dense ω-orderable sets

Blueprint chapter `chap:dense-omega` (`blueprint/src/chapters/dense-omega.tex`).
-/

namespace FHW

open Set

/-- `D` is a dense ω-orderable set for `S` (Definition `def:dense-omega`). -/
structure DefStructure.IsDenseOmegaOrderable (S : DefStructure) (D : Set ℝ) : Prop where
  /-- (D1) `D` is definable. -/
  def_D : S.Def {x : Fin 1 → ℝ | x 0 ∈ D}
  /-- (D2) `D` is dense in some interval `(u, v)` with `u < v`. -/
  dense : ∃ u v : ℝ, u < v ∧ ∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo u v → (D ∩ Ioo a b).Nonempty
  /-- (D3) There is a definable ω-order on `D`. -/
  omega : ∃ prec : ℝ → ℝ → Prop, IsOmegaOrder D prec ∧ S.Def {x : Fin 2 → ℝ | prec (x 0) (x 1)}

/-- Lemma `lem:fhw-dense`: agreement with Definition 3.1 of Fornasiero–Hieronymi–Walsberg. -/
theorem DefStructure.isDenseOmegaOrderable_of {S : DefStructure} {D V : Set ℝ}
    {lhd : ℝ → ℝ → Prop} (hD : S.Def {x : Fin 1 → ℝ | x 0 ∈ D}) (hV_open : IsOpen V)
    (hV_ne : V.Nonempty)
    (hdense : ∀ a b : ℝ, a < b → Ioo a b ⊆ V → (D ∩ Ioo a b).Nonempty)
    (hlhd : S.Def {x : Fin 2 → ℝ | lhd (x 0) (x 1)})
    (horder : ∃ μ : ℝ → ℕ, BijOn μ D univ ∧ ∀ x ∈ D, ∀ y ∈ D, (lhd x y ↔ μ x < μ y)) :
    S.IsDenseOmegaOrderable D := by
  obtain ⟨u, hu⟩ := hV_ne
  obtain ⟨v, huv, hUV⟩ := exists_Icc_subset_of_isOpen hV_open hu
  obtain ⟨hω, -⟩ := isOmegaOrder_restrict horder
  refine ⟨hD, ⟨u, v, huv, fun a b hab hsub ↦
    hdense a b hab (hsub.trans (Ioo_subset_Icc_self.trans hUV))⟩, ⟨_, hω, ?_⟩⟩
  exact ((DefPred.mem hD 0).and ((DefPred.mem hD 1).and (DefPred.prec hlhd 0 1))).of_iff
    fun _ ↦ Iff.rfl

/-- `NoDense(S)` (Definition `def:no-dense`): no `D ⊆ ℝ` is a dense ω-orderable set for `S`. -/
def DefStructure.NoDenseOmega (S : DefStructure) : Prop :=
  ∀ D : Set ℝ, ¬S.IsDenseOmegaOrderable D

end FHW
