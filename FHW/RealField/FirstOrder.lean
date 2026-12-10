import FHW.Definability.Bridge
import FHW.RealField.Discrete
import Mathlib

/-!
# Expansions of the real field: first-order forms

Blueprint chapter `chap:field-fo` (`blueprint/src/chapters/field-first-order.tex`).
-/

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
