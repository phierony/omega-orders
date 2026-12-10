import FHW.Definability.Structure
import Mathlib.ModelTheory.Definability

/-!
# First-order definability

Blueprint chapter `chap:bridge` (`blueprint/src/chapters/bridge.tex`).
-/

namespace FHW

open Set

/-- Lemma `lem:bridge`: the sets that are `L`-definable with parameters from `ℝ`
(`Set.Definable Set.univ L X`) form a definability structure, provided the order of `ℝ` is
definable. -/
def DefStructure.ofLanguage (L : FirstOrder.Language) [L.Structure ℝ]
    (hlt : (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1}) : DefStructure where
  Def X := (univ : Set ℝ).Definable L X
  def_empty := Set.definable_empty
  def_inter hX hY := hX.inter hY
  def_compl hX := hX.compl
  def_reindex σ := fun hX ↦ hX.preimage_comp σ
  def_exists := by
    intro α _ X hX
    -- the set is the image of `X` under `y ↦ y ∘ some`
    convert hX.image_comp (some : α → Option α) using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨_, ht, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y none, ?_⟩
      convert hy
      funext o
      cases o <;> rfl
  def_lt := hlt
  def_const a := Set.Definable.singleton_of_mem (L := L) (Set.mem_univ a)

end FHW
