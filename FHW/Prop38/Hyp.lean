import FHW.Definability.Structure
import FHW.Order.OmegaOrder
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Proposition 3.8: hypotheses

Blueprint chapter `chap:prop38` (`blueprint/src/chapters/prop38-hyp.tex`).
-/

namespace FHW

open Set

/-- The hypotheses `Hyp` of Proposition 3.8 (Definition `def:hyp`), for a definability
structure `S`, sets `U, D ⊆ ℝ`, a relation `prec` (written `≺`) and `g : ℝ⁴ → ℝ`, curried and
written `g c a b d`. -/
structure Hyp (S : DefStructure) (U D : Set ℝ) (prec : ℝ → ℝ → Prop)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- (H0) `U` is open. -/
  isOpen_U : IsOpen U
  /-- (H0) `U` is order-connected. -/
  ordConnected_U : U.OrdConnected
  /-- (H0) `U` is nonempty. -/
  nonempty_U : U.Nonempty
  /-- (H1) `≺` is an ω-order on `D`. -/
  omega : IsOmegaOrder D prec
  /-- (H2) `D` is dense in `U`. -/
  dense : ∀ a b : ℝ, a < b → Ioo a b ⊆ U → (Ioo a b ∩ D).Nonempty
  /-- (H3) `g` maps into `D` when `d ∈ D` (never used). -/
  g_mem : ∀ c a b d : ℝ, d ∈ D → g c a b d ∈ D
  /-- (H4) Every `e ⪯ d` is decoded on a subset of `(a, b)` with nonempty interior. -/
  interior_nonempty : ∀ a ∈ U, ∀ b ∈ U, a < b → ∀ d e : ℝ, Preceq D prec e d →
    (interior ({c | g c a b d = e} ∩ Ioo a b)).Nonempty
  /-- (H5) `D` is definable. -/
  def_D : S.Def {x : Fin 1 → ℝ | x 0 ∈ D}
  /-- (H5) `≺` is definable. -/
  def_prec : S.Def {x : Fin 2 → ℝ | prec (x 0) (x 1)}
  /-- (H5) The graph `Γ_g` of `g` on `ℝ³ × D` is definable. -/
  def_graph : S.Def {x : Fin 5 → ℝ | x 3 ∈ D ∧ x 4 = g (x 0) (x 1) (x 2) (x 3)}

end FHW
