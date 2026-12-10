import Mathlib
import FHW.Field
import FHW.Analysis.DiscreteSets
import FHW.RealField.Discrete

namespace FHW

open Set

variable {ι : Type} [Fintype ι]
variable {D : Set (ι → ℝ)} {x : ι → ℝ}

omit [Fintype ι] in
/-- Corollary `cor:discrete-fo`: first-order form. `D ⊆ ℝ^ι` is discrete in Mathlib's sense. -/
theorem def_int_of_discrete_firstOrder [Finite ι] {L : FirstOrder.Language} [L.Structure ℝ]
    (hlt : (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1})
    (hadd : (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 2 = x 0 + x 1})
    (hmul : (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 2 = x 0 * x 1})
    (hD : IsDiscrete D) (hD_def : (univ : Set ℝ).Definable L D) {f : (ι → ℝ) → ℝ}
    (hf : (univ : Set ℝ).Definable L {x : Option ι → ℝ | x ∘ some ∈ D ∧ x none = f (x ∘ some)})
    (hE : (interior (closure (f '' D))).Nonempty) :
    (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ range ((↑) : ℤ → ℝ)} ∧
      ∀ (κ : Type) [Finite κ] (W : Set (κ → ℝ)), IsOpen W → (univ : Set ℝ).Definable L W := by
  have : Fintype ι := Fintype.ofFinite ι
  exact DefStructure.def_int_of_discrete (S := DefStructure.ofLanguage L hlt) ⟨hadd, hmul⟩
    (isDiscreteSet_iff.2 hD) hD_def hf hE

end FHW
