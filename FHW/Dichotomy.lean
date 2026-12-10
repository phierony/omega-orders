import FHW.RealField.Integers
import FHW.SBCT.Main

/-!
# A dichotomy for expansions of the real field

Blueprint chapter `chap:dichotomy` (`blueprint/src/chapters/dichotomy.tex`). This is the only
module that imports both Part III and Part IV.
-/

namespace FHW

open Set

/-- Corollary `cor:field-dichotomy`: an expansion of the real field defines `ℤ`, or every `D_Σ`
set has nonempty interior or is nowhere dense. -/
theorem DefStructure.field_dichotomy {S : DefStructure} (hS : S.ExpandsField) :
    S.Def {x : Fin 1 → ℝ | x 0 ∈ range ((↑) : ℤ → ℝ)} ∨
      ∀ (α : Type) [Finite α] (A : Set (α → ℝ)), S.IsDSigma A →
        (interior A).Nonempty ∨ IsNowhereDense A := by
  by_cases hND : S.NoDenseOmega
  · exact Or.inr fun _ _ _ hA ↦ DefStructure.sbct hS.expandsAdd hND hA
  · -- some `D` is a dense ω-orderable set, so `ℤ` is definable
    obtain ⟨D, hD⟩ : ∃ D, S.IsDenseOmegaOrderable D := by
      by_contra hcon
      exact hND fun D hD ↦ hcon ⟨D, hD⟩
    exact Or.inl (DefStructure.def_int hS hD)

end FHW
