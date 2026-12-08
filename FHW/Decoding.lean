import Mathlib
import FHW.Density

/-!
# Neighbours, left approximations and decoding (Chapter 7 of the blueprint)

The blueprint assumes in this chapter that `≺` is an ω-order on `D`. None of the lemmas below
uses this, so their Lean statements hold for an arbitrary relation `prec`.
-/

namespace FHW

open Set

variable {D : Set ℝ} {prec : ℝ → ℝ → Prop} {g : ℝ → ℝ → ℝ → ℝ → ℝ}

/-- `IsLeftNbr D prec c e x`: `x` is the largest element of `D_{⪯ e}` below `c`
(Definition `def:nbr`). -/
def IsLeftNbr (D : Set ℝ) (prec : ℝ → ℝ → Prop) (c e x : ℝ) : Prop :=
  e ∈ D ∧ Preceq D prec x e ∧ x < c ∧ ∀ y, Preceq D prec y e → y < c → y ≤ x

/-- `IsRightNbr D prec c e x`: `x` is the smallest element of `D_{⪯ e}` above `c`
(Definition `def:nbr`). -/
def IsRightNbr (D : Set ℝ) (prec : ℝ → ℝ → Prop) (c e x : ℝ) : Prop :=
  e ∈ D ∧ Preceq D prec x e ∧ c < x ∧ ∀ y, Preceq D prec y e → c < y → x ≤ y

/-- Lemma `lem:nbr-unique` for left neighbours. -/
theorem IsLeftNbr.unique {c e x x' : ℝ} (hx : IsLeftNbr D prec c e x)
    (hx' : IsLeftNbr D prec c e x') : x = x' := by
  obtain ⟨-, hxe, hxc, hx⟩ := hx
  obtain ⟨-, hx'e, hx'c, hx'⟩ := hx'
  exact le_antisymm (hx' x hxe hxc) (hx x' hx'e hx'c)

/-- Lemma `lem:nbr-unique` for right neighbours. -/
theorem IsRightNbr.unique {c e x x' : ℝ} (hx : IsRightNbr D prec c e x)
    (hx' : IsRightNbr D prec c e x') : x = x' := by
  obtain ⟨-, hxe, hxc, hx⟩ := hx
  obtain ⟨-, hx'e, hx'c, hx'⟩ := hx'
  exact le_antisymm (hx x' hx'e hx'c) (hx' x hxe hxc)

/-- Lemma `lem:nbr-gap` for left neighbours. -/
theorem isLeftNbr_of_gap {d α β c : ℝ} (hd : d ∈ D) (hα : Preceq D prec α d)
    (hαc : α < c) (hcβ : c < β)
    (hgap : ∀ y, Preceq D prec y d → y ∉ Ioo α β) : IsLeftNbr D prec c d α := by
  refine ⟨hd, hα, hαc, fun y hy hyc ↦ ?_⟩
  by_contra hyα
  exact hgap y hy ⟨not_le.1 hyα, hyc.trans hcβ⟩

/-- Lemma `lem:nbr-gap` for right neighbours. -/
theorem isRightNbr_of_gap {d α β c : ℝ} (hd : d ∈ D)
    (hβ : Preceq D prec β d) (hαc : α < c) (hcβ : c < β)
    (hgap : ∀ y, Preceq D prec y d → y ∉ Ioo α β) : IsRightNbr D prec c d β := by
  refine ⟨hd, hβ, hcβ, fun y hy hcy ↦ ?_⟩
  by_contra hβy
  exact hgap y hy ⟨hαc.trans hcy, not_le.1 hβy⟩

/-- The left approximations `𝓛(c) = {e | LN(c, e, e)}` of `c` (Definition `def:leftapprox`). -/
def leftApprox (D : Set ℝ) (prec : ℝ → ℝ → Prop) (c : ℝ) : Set ℝ :=
  {e | IsLeftNbr D prec c e e}

/-- Lemma `lem:leftapprox-iff`. -/
theorem mem_leftApprox_iff {c e : ℝ} :
    e ∈ leftApprox D prec c ↔ e ∈ D ∧ e < c ∧ ¬∃ y, prec y e ∧ e < y ∧ y < c := by
  constructor
  · rintro ⟨he, -, hec, hmax⟩
    refine ⟨he, hec, ?_⟩
    rintro ⟨y, hye, hey, hyc⟩
    exact absurd (hmax y (Or.inl hye) hyc) (not_le.2 hey)
  · rintro ⟨he, hec, hno⟩
    change IsLeftNbr D prec c e e
    refine ⟨he, Or.inr ⟨rfl, he⟩, hec, fun y hy hyc ↦ ?_⟩
    rcases hy with hye | ⟨rfl, -⟩
    · by_contra hey
      exact hno ⟨y, hye, not_le.1 hey, hyc⟩
    · exact le_rfl

/-- Lemma `lem:leftapprox-gap`. -/
theorem mem_leftApprox_of_gap {d c y : ℝ} (hd : d ∈ D) (hc : c ∈ Ioo d y)
    (hgap : ∀ e ∈ initSeg D prec d, e ∉ Ioo d y) : d ∈ leftApprox D prec c := by
  refine mem_leftApprox_iff.2 ⟨hd, hc.1, ?_⟩
  rintro ⟨y', hy'd, hdy', hy'c⟩
  exact hgap y' (Or.inl hy'd) ⟨hdy', hy'c.trans hc.2⟩

/-- Lemma `lem:leftapprox-not` (1). -/
theorem not_mem_leftApprox_of_lt {d e c : ℝ} (hde : prec d e) (hed : e < d) (hdc : d < c) :
    e ∉ leftApprox D prec c := fun he ↦
  (mem_leftApprox_iff.1 he).2.2 ⟨d, hde, hed, hdc⟩

/-- Lemma `lem:leftapprox-not` (2). -/
theorem not_mem_leftApprox_of_le {c e : ℝ} (hce : c ≤ e) : e ∉ leftApprox D prec c := fun he ↦
  absurd hce (not_le.2 (mem_leftApprox_iff.1 he).2.1)

/-- `Decodes D prec g c e z`: at stage `e`, the real `c` decodes to `z`
(Definition `def:decodes`). -/
def Decodes (D : Set ℝ) (prec : ℝ → ℝ → Prop) (g : ℝ → ℝ → ℝ → ℝ → ℝ) (c e z : ℝ) : Prop :=
  ∃ a b, IsLeftNbr D prec c e a ∧ IsRightNbr D prec c e b ∧ z = g c a b e

/-- Lemma `lem:decodes-unique`. -/
theorem Decodes.unique {c e z z' : ℝ} (hz : Decodes D prec g c e z)
    (hz' : Decodes D prec g c e z') : z = z' := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hz
  obtain ⟨a', b', ha', hb', rfl⟩ := hz'
  rw [ha.unique ha', hb.unique hb']

/-- The coded set `Y_ι(δ, γ, c) ⊆ ℝ^ι` (Definition `def:coded`): `δ` is the first stage, `γ` the
stage real and `c` the tuple of coding reals. -/
def codedSet (D : Set ℝ) (prec : ℝ → ℝ → Prop) (g : ℝ → ℝ → ℝ → ℝ → ℝ) {ι : Type*}
    (δ γ : ℝ) (c : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∃ e, e ∈ leftApprox D prec γ ∧ Preceq D prec δ e ∧ ∀ i, Decodes D prec g (c i) e (x i)}

end FHW
