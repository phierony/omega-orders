import FHW.Definability.Bridge
import FHW.SBCT.Main

/-!
# The Strong Baire Category Theorem: first-order form

Blueprint chapter `chap:sbct-fo` (`blueprint/src/chapters/sbct-first-order.tex`).
-/

namespace FHW

open Set

/-- Corollary `cor:sbct-fo`: let `L` be a first-order expansion of `(ℝ, <, +)` that defines no set
`D` dense in a nonempty open set `V` together with a definable relation `lhd` such that
`(D, lhd)` has order type `ω`. Let `A ⊆ ℝ^α`, `α` finite, be the union of a definable monotone
two-parameter family of compact sets. Then `A` has nonempty interior or is nowhere dense, and
if `A` is dense in an open set `W`, so is its interior. -/
theorem sbct_firstOrder {L : FirstOrder.Language} [L.Structure ℝ]
    (hlt : (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1})
    (hadd : (univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 2 = x 0 + x 1})
    (hno : ∀ (D V : Set ℝ) (lhd : ℝ → ℝ → Prop),
      (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ D} → IsOpen V → V.Nonempty →
      (∀ a b : ℝ, a < b → Ioo a b ⊆ V → (D ∩ Ioo a b).Nonempty) →
      (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | lhd (x 0) (x 1)} →
      ¬∃ μ : ℝ → ℕ, BijOn μ D univ ∧ ∀ x ∈ D, ∀ y ∈ D, (lhd x y ↔ μ x < μ y))
    {α : Type} [Finite α] {X : ℝ → ℝ → Set (α → ℝ)}
    (hX_def : (univ : Set ℝ).Definable L {w : α ⊕ Fin 2 → ℝ |
      0 < w (.inr 0) ∧ 0 < w (.inr 1) ∧ w ∘ Sum.inl ∈ X (w (.inr 0)) (w (.inr 1))})
    (hX_cpt : ∀ ⦃r s : ℝ⦄, 0 < r → 0 < s → IsCompact (X r s))
    (hX_mono : ∀ ⦃r r' s s' : ℝ⦄, 0 < r → r ≤ r' → 0 < s' → s' ≤ s → X r s ⊆ X r' s')
    {A : Set (α → ℝ)} (hA : A = ⋃ r > 0, ⋃ s > 0, X r s) :
    ((interior A).Nonempty ∨ IsNowhereDense A) ∧
      ∀ W : Set (α → ℝ), IsOpen W → W ⊆ closure A → W ⊆ closure (interior A) := by
  let S := DefStructure.ofLanguage L hlt
  have hS : S.ExpandsAdd := ⟨hadd⟩
  -- a dense ω-orderable set for `S` would be excluded by `hno`
  have hND : S.NoDenseOmega := fun D ⟨hD, ⟨u, v, huv, hdense⟩, ⟨prec, hω, hprec⟩⟩ ↦
    hno D (Ioo u v) prec hD isOpen_Ioo (nonempty_Ioo.2 huv) hdense hprec hω.exists_rank
  have hAD : S.IsDSigma A := ⟨X, hX_cpt, hX_mono, hA, hX_def⟩
  exact ⟨DefStructure.sbct hS hND hAD, fun W hW hWA ↦ DefStructure.sbct_dense hS hND hAD hW hWA⟩

end FHW
