import Mathlib
import FHW.Main
import FHW.Definability.DenseOmega
import FHW.Definability.Field
import FHW.RealField.Squeeze
import FHW.RealField.Decoding
import FHW.RealField.Integers

namespace FHW

open Set

/-- Corollary `cor:field-fo`, first part: an expansion of the real field that defines a dense
ω-orderable set (in the sense of Fornasiero–Hieronymi–Walsberg) defines `ℤ`. -/
theorem def_int_firstOrder {L : FirstOrder.Language} [L.Structure ℝ]
    (hlt : (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1})
    (hadd : (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 2 = x 0 + x 1})
    (hmul : (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 2 = x 0 * x 1})
    {D V : Set ℝ} {lhd : ℝ → ℝ → Prop}
    (hD : (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ D})
    (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hdense : ∀ a b : ℝ, a < b → Ioo a b ⊆ V → (D ∩ Ioo a b).Nonempty)
    (hlhd : (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | lhd (x 0) (x 1)})
    (horder : ∃ μ : ℝ → ℕ, BijOn μ D univ ∧ ∀ x ∈ D, ∀ y ∈ D, (lhd x y ↔ μ x < μ y)) :
    (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ range ((↑) : ℤ → ℝ)} :=
  DefStructure.def_int (S := DefStructure.ofLanguage L hlt) ⟨hadd, hmul⟩
    (DefStructure.isDenseOmegaOrderable_of (S := DefStructure.ofLanguage L hlt) hD hV_open
      hV_ne hdense hlhd horder)

/-- Corollary `cor:field-fo`, second part: such an expansion defines every open subset of every
`ℝ^ι`, `ι` finite. -/
theorem def_isOpen_firstOrder {L : FirstOrder.Language} [L.Structure ℝ]
    (hlt : (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1})
    (hadd : (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 2 = x 0 + x 1})
    (hmul : (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 2 = x 0 * x 1})
    {D V : Set ℝ} {lhd : ℝ → ℝ → Prop}
    (hD : (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ D})
    (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hdense : ∀ a b : ℝ, a < b → Ioo a b ⊆ V → (D ∩ Ioo a b).Nonempty)
    (hlhd : (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | lhd (x 0) (x 1)})
    (horder : ∃ μ : ℝ → ℕ, BijOn μ D univ ∧ ∀ x ∈ D, ∀ y ∈ D, (lhd x y ↔ μ x < μ y))
    {ι : Type} [Finite ι] {W : Set (ι → ℝ)} (hW : IsOpen W) :
    (univ : Set ℝ).Definable L W :=
  DefStructure.def_isOpen (S := DefStructure.ofLanguage L hlt) ⟨hadd, hmul⟩
    (DefStructure.isDenseOmegaOrderable_of (S := DefStructure.ofLanguage L hlt) hD hV_open
      hV_ne hdense hlhd horder) hW

end FHW
