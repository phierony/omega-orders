import FHW.Definability.Bridge
import FHW.Prop38.Main
import Mathlib

/-!
# Proposition 3.8: first-order form

Blueprint chapter `chap:prop38-fo` (`blueprint/src/chapters/prop38-first-order.tex`).
-/

namespace FHW

open Set

variable {S : DefStructure} {U D : Set ℝ} {prec : ℝ → ℝ → Prop} {g : ℝ → ℝ → ℝ → ℝ → ℝ}

/-- Corollary `cor:fo`: Proposition 3.8 in first-order form. `L` is a language for which `ℝ`
is an `L`-structure in which `<` is definable with parameters; `U` is a nonempty open interval
(possibly unbounded), `D` is ordered by `⊲` (`lhd`) in order type `ω`, and `g : ℝ³ × D → D`. -/
theorem prop_3_8_firstOrder {L : FirstOrder.Language} [L.Structure ℝ]
    (hlt : (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1})
    {U D : Set ℝ} {lhd : ℝ → ℝ → Prop} {g : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hU_open : IsOpen U) (hU_conn : U.OrdConnected) (hU_ne : U.Nonempty)
    (hD_def : (univ : Set ℝ).Definable L {x : Fin 1 → ℝ | x 0 ∈ D})
    (hlhd_def : (univ : Set ℝ).Definable L {x : Fin 2 → ℝ | lhd (x 0) (x 1)})
    (horder : ∃ μ : ℝ → ℕ, BijOn μ D univ ∧ ∀ x ∈ D, ∀ y ∈ D, (lhd x y ↔ μ x < μ y))
    (hg_mem : ∀ c a b d : ℝ, d ∈ D → g c a b d ∈ D)
    (hg_def : (univ : Set ℝ).Definable L
      {x : Fin 5 → ℝ | x 3 ∈ D ∧ x 4 = g (x 0) (x 1) (x 2) (x 3)})
    (hdense : ∀ a b : ℝ, a < b → Ioo a b ⊆ U → (Ioo a b ∩ D).Nonempty)
    (hg : ∀ a ∈ U, ∀ b ∈ U, a < b → ∀ e ∈ D, ∀ d ∈ D, (lhd e d ∨ e = d) →
      (interior ({c | g c a b d = e} ∩ Ioo a b)).Nonempty) :
    (∀ (ι : Type) [Finite ι] (A : Set (ι → ℝ)), A ⊆ univ.pi (fun _ ↦ D) →
        (univ : Set ℝ).Definable L A) ∧
      ∀ (ι : Type) [Finite ι] (W : Set (ι → ℝ)), IsOpen W → W ⊆ univ.pi (fun _ ↦ U) →
        (univ : Set ℝ).Definable L W := by
  -- the restriction `≺` of `⊲` to `D` is an ω-order on `D`
  obtain ⟨hω, hpreceq⟩ := isOmegaOrder_restrict horder
  have hD : (DefStructure.ofLanguage L hlt).Def {x : Fin 1 → ℝ | x 0 ∈ D} := hD_def
  have hlhd : (DefStructure.ofLanguage L hlt).Def {x : Fin 2 → ℝ | lhd (x 0) (x 1)} := hlhd_def
  have hprec : (DefStructure.ofLanguage L hlt).Def
      {x : Fin 2 → ℝ | x 0 ∈ D ∧ x 1 ∈ D ∧ lhd (x 0) (x 1)} :=
    ((DefStructure.DefPred.mem hD 0).and ((DefStructure.DefPred.mem hD 1).and
      (DefStructure.DefPred.prec hlhd 0 1))).of_iff fun _ ↦ Iff.rfl
  have hyp : Hyp (DefStructure.ofLanguage L hlt) U D (fun x y ↦ x ∈ D ∧ y ∈ D ∧ lhd x y) g :=
    { isOpen_U := hU_open
      ordConnected_U := hU_conn
      nonempty_U := hU_ne
      omega := hω
      dense := hdense
      g_mem := hg_mem
      interior_nonempty := fun a ha b hb hab d e hed ↦ by
        obtain ⟨heD, hdD, -⟩ := hω.preceq_iff.1 hed
        exact hg a ha b hb hab e heD d hdD ((hpreceq e heD d hdD).1 hed)
      def_D := hD
      def_prec := hprec
      def_graph := hg_def }
  obtain ⟨h1, h2⟩ := prop_3_8 hyp
  exact ⟨fun ι _ A hA ↦ h1 ι A hA, fun ι _ W hW hWU ↦ h2 ι W hW hWU⟩

end FHW
