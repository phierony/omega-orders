import FHW.Definability.DenseOmega
import FHW.Definability.Field
import FHW.Prop38.Hyp
import FHW.RealField.Squeeze
import Mathlib

/-!
# Decoding with the field operations

Blueprint chapter `chap:field-decoding` (`blueprint/src/chapters/field-decoding.tex`).
-/

namespace FHW

open Set

/-- The equation `z = h_{a,b}(y)` as a disjunction of polynomial conditions. -/
theorem squeeze_eq_iff (a b y z : ℝ) : z = squeeze a b y ↔
    (0 ≤ y ∧ 2 * (z - a) * (1 + y) = (b - a) * (1 + 2 * y)) ∨
      (y < 0 ∧ 2 * (z - a) * (1 - y) = b - a) := by
  rcases lt_or_ge y 0 with hy | hy
  · have h1 : (1 - y) ≠ 0 := (by linarith : (0 : ℝ) < 1 - y).ne'
    simp only [squeeze, theta_of_neg hy, hy, not_le.2 hy, false_and, true_and, false_or]
    constructor
    · intro h
      rw [h]
      field_simp
      ring
    · intro h
      field_simp
      linarith
  · have h1 : (1 + y) ≠ 0 := (by linarith : (0 : ℝ) < 1 + y).ne'
    simp only [squeeze, theta_of_nonneg hy, hy, not_lt.2 hy, false_and, true_and, or_false]
    constructor
    · intro h
      rw [h]
      field_simp
      ring
    · intro h
      field_simp
      linarith

/-- Lemma `lem:theta-def`: the squeeze map is definable. -/
protected theorem DefStructure.DefPred.squeeze {S : DefStructure} (hS : S.ExpandsField)
    {α : Type} [Finite α] (i j k l : α) :
    S.DefPred fun x : α → ℝ ↦ x l = FHW.squeeze (x i) (x j) (x k) := by
  open MvPolynomial in
  have h := ((DefPred.poly_le hS 0 (X k)).and
      (DefPred.poly_eq hS (2 * (X l - X i) * (1 + X k)) ((X j - X i) * (1 + 2 * X k)))).or
    ((DefPred.poly_lt hS (X k) 0).and
      (DefPred.poly_eq hS (2 * (X l - X i) * (1 - X k)) (X j - X i)))
  refine h.of_iff fun x ↦ ?_
  simp only [map_zero, map_mul, map_sub, map_add, map_one, map_ofNat, MvPolynomial.eval_X]
  exact (squeeze_eq_iff (x i) (x j) (x k) (x l)).symm

/-! ### The decoding function -/

/-- The set `S(c, a, b, d) = {e | e ⪯ d ∧ h_{a,b}(e) ≤ c}` (Definition `def:gfield`). -/
def gFieldSet (D : Set ℝ) (prec : ℝ → ℝ → Prop) (c a b d : ℝ) : Set ℝ :=
  {e | Preceq D prec e d ∧ squeeze a b e ≤ c}

open scoped Classical in
/-- The decoding function `g` for the field (Definition `def:gfield`): the largest element of
`S(c, a, b, d)` if `a < b` and `S(c, a, b, d)` is nonempty, and `d` otherwise. The largest
element is taken as `sSup`, which is the maximum of a finite nonempty set. -/
noncomputable def gField (D : Set ℝ) (prec : ℝ → ℝ → Prop) (c a b d : ℝ) : ℝ :=
  if a < b ∧ (gFieldSet D prec c a b d).Nonempty then sSup (gFieldSet D prec c a b d) else d

/-- Lemma `lem:gfield-spec`. -/
theorem gField_spec {D : Set ℝ} {prec : ℝ → ℝ → Prop} (hω : IsOmegaOrder D prec)
    (c a b d : ℝ) :
    (a < b ∧ (gFieldSet D prec c a b d).Nonempty →
        gField D prec c a b d ∈ gFieldSet D prec c a b d ∧
          ∀ e ∈ gFieldSet D prec c a b d, e ≤ gField D prec c a b d) ∧
      (¬(a < b ∧ (gFieldSet D prec c a b d).Nonempty) → gField D prec c a b d = d) ∧
      (d ∈ D → gField D prec c a b d ∈ D) := by
  have hfin : (gFieldSet D prec c a b d).Finite :=
    (hω.initSeg_finite d).subset fun _ he ↦ he.1
  have h1 : a < b ∧ (gFieldSet D prec c a b d).Nonempty →
      gField D prec c a b d ∈ gFieldSet D prec c a b d ∧
        ∀ e ∈ gFieldSet D prec c a b d, e ≤ gField D prec c a b d := by
    intro hc
    rw [gField, ite_eq_left hc]
    exact ⟨hc.2.csSup_mem hfin, fun e he ↦ le_csSup hfin.bddAbove he⟩
  have h2 : ¬(a < b ∧ (gFieldSet D prec c a b d).Nonempty) → gField D prec c a b d = d := by
    intro hc
    rw [gField, ite_eq_right hc]
  refine ⟨h1, h2, fun hd ↦ ?_⟩
  by_cases hc : a < b ∧ (gFieldSet D prec c a b d).Nonempty
  · exact (hω.preceq_iff.1 (h1 hc).1.1).1
  · rw [h2 hc]
    exact hd

/-- `y = g(c, a, b, d)` in terms of `S(c, a, b, d)` (the claim in the proof of
Lemma `lem:gfield-def`). -/
theorem gField_eq_iff {D : Set ℝ} {prec : ℝ → ℝ → Prop} (hω : IsOmegaOrder D prec)
    (c a b d y : ℝ) :
    y = gField D prec c a b d ↔
      ((a < b ∧ (gFieldSet D prec c a b d).Nonempty) →
        y ∈ gFieldSet D prec c a b d ∧ ∀ e ∈ gFieldSet D prec c a b d, e ≤ y) ∧
      (¬(a < b ∧ (gFieldSet D prec c a b d).Nonempty) → y = d) := by
  obtain ⟨h1, h2, -⟩ := gField_spec hω c a b d
  constructor
  · rintro rfl
    exact ⟨h1, h2⟩
  · rintro ⟨hpos, hneg⟩
    by_cases hc : a < b ∧ (gFieldSet D prec c a b d).Nonempty
    · obtain ⟨hy, hymax⟩ := hpos hc
      obtain ⟨hg, hgmax⟩ := h1 hc
      exact le_antisymm (hgmax _ hy) (hymax _ hg)
    · rw [h2 hc]
      exact hneg hc

open DefStructure in
/-- Membership in `S(c, a, b, d)` is definable. -/
theorem defPred_mem_gFieldSet {S : DefStructure} (hS : S.ExpandsField) {D : Set ℝ}
    {prec : ℝ → ℝ → Prop} (hD : S.Def {x : Fin 1 → ℝ | x 0 ∈ D})
    (hprec : S.Def {x : Fin 2 → ℝ | prec (x 0) (x 1)}) {α : Type} [Finite α] (c a b d e : α) :
    S.DefPred fun x : α → ℝ ↦ x e ∈ gFieldSet D prec (x c) (x a) (x b) (x d) := by
  refine ((DefPred.preceq hD hprec e d).and (DefPred.exists_option
    ((DefPred.squeeze hS (some a) (some b) (some e) none).and
      (DefPred.le none (some c))))).of_iff fun x ↦ ?_
  change (Preceq D prec (x e) (x d) ∧ ∃ z, z = squeeze (x a) (x b) (x e) ∧ z ≤ x c) ↔
    Preceq D prec (x e) (x d) ∧ squeeze (x a) (x b) (x e) ≤ x c
  constructor
  · rintro ⟨h1, z, rfl, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, _, rfl, h2⟩

/-- Lemma `lem:gfield-def`: the graph of `g` is definable. -/
theorem def_graph_gField {S : DefStructure} (hS : S.ExpandsField) {D : Set ℝ}
    {prec : ℝ → ℝ → Prop} (hD : S.Def {x : Fin 1 → ℝ | x 0 ∈ D}) (hω : IsOmegaOrder D prec)
    (hprec : S.Def {x : Fin 2 → ℝ | prec (x 0) (x 1)}) :
    S.Def {x : Fin 5 → ℝ | x 3 ∈ D ∧ x 4 = gField D prec (x 0) (x 1) (x 2) (x 3)} := by
  -- variables `(c, a, b, d, y) = (x 0, …, x 4)`; the bound `e` is `none : Option (Fin 5)`
  have hσ := defPred_mem_gFieldSet hS hD hprec (some 0) (some 1) (some 2) (some 3)
    (none : Option (Fin 5))
  have hΦ := (DefStructure.DefPred.lt (S := S) (1 : Fin 5) 2).and
    (DefStructure.DefPred.exists_option hσ)
  have hΨ := (defPred_mem_gFieldSet hS hD hprec (0 : Fin 5) 1 2 3 4).and
    (DefStructure.DefPred.forall_option (hσ.imp (DefStructure.DefPred.le none (some 4))))
  have h := (DefStructure.DefPred.mem hD (3 : Fin 5)).and
    ((hΦ.imp hΨ).and (hΦ.not.imp (DefStructure.DefPred.eq 4 3)))
  change S.DefPred fun x : Fin 5 → ℝ ↦ x 3 ∈ D ∧ x 4 = gField D prec (x 0) (x 1) (x 2) (x 3)
  exact h.of_iff fun x ↦ and_congr_right fun _ ↦
    (gField_eq_iff hω (x 0) (x 1) (x 2) (x 3) (x 4)).symm

/-- Lemma `lem:gfield-interval`: `g` takes the value `e` on an open interval. -/
theorem gField_eq_on_Ioo {D : Set ℝ} {prec : ℝ → ℝ → Prop} (hω : IsOmegaOrder D prec)
    {a b d e : ℝ} (hab : a < b) (hed : Preceq D prec e d) :
    ∃ κ μ, κ < μ ∧ Ioo κ μ ⊆ Ioo a b ∧ ∀ c ∈ Ioo κ μ, gField D prec c a b d = e := by
  -- `μ` is the least element of `{b} ∪ {h_{a,b}(e') | e' ⪯ d, e < e'}`
  have hsub : {e' | e' ∈ initSeg D prec d ∧ e < e'} ⊆ initSeg D prec d := fun _ he' ↦ he'.1
  have hTfin : (insert b (squeeze a b '' {e' | e' ∈ initSeg D prec d ∧ e < e'})).Finite :=
    (((hω.initSeg_finite d).subset hsub).image _).insert b
  obtain ⟨μ, hμT, hμmin⟩ := Set.exists_min_image _ id hTfin ⟨b, mem_insert _ _⟩
  have hκ := squeeze_mem_Ioo hab e
  have hμb : μ ≤ b := hμmin b (mem_insert _ _)
  have hκμ : squeeze a b e < μ := by
    rcases hμT with rfl | ⟨e', he', rfl⟩
    · exact hκ.2
    · exact squeeze_strictMono hab he'.2
  refine ⟨squeeze a b e, μ, hκμ, Ioo_subset_Ioo hκ.1.le hμb, fun c hc ↦ ?_⟩
  have hmem : e ∈ gFieldSet D prec c a b d := ⟨hed, hc.1.le⟩
  obtain ⟨hg, hgmax⟩ := (gField_spec hω c a b d).1 ⟨hab, e, hmem⟩
  refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (hgmax e hmem)
  have h1 : squeeze a b (gField D prec c a b d) ∈
      insert b (squeeze a b '' {e' | e' ∈ initSeg D prec d ∧ e < e'}) :=
    mem_insert_of_mem _ ⟨_, ⟨hg.1, hlt⟩, rfl⟩
  have h2 : μ ≤ squeeze a b (gField D prec c a b d) := hμmin _ h1
  have h3 : squeeze a b (gField D prec c a b d) ≤ c := hg.2
  linarith [hc.2]

/-- Lemma `lem:gfield-interval`: `g` satisfies hypothesis (H4). -/
theorem interior_gField_nonempty {D : Set ℝ} {prec : ℝ → ℝ → Prop} (hω : IsOmegaOrder D prec)
    {a b d e : ℝ} (hab : a < b) (hed : Preceq D prec e d) :
    (interior ({c | gField D prec c a b d = e} ∩ Ioo a b)).Nonempty := by
  obtain ⟨κ, μ, hκμ, hsub, heq⟩ := gField_eq_on_Ioo hω hab hed
  obtain ⟨c, hc⟩ := nonempty_Ioo.2 hκμ
  have hsub' : Ioo κ μ ⊆ {c | gField D prec c a b d = e} ∩ Ioo a b :=
    fun c' hc' ↦ ⟨heq c' hc', hsub hc'⟩
  exact ⟨c, interior_maximal hsub' isOpen_Ioo hc⟩

/-- Lemma `lem:field-hyp`: `Hyp` holds for `S`, `U = (u, v)`, `D`, `≺` and `g`, where `D`
satisfies (D1), (D2) for `u < v`, and (D3) for `≺`. -/
theorem hyp_gField {S : DefStructure} (hS : S.ExpandsField) {D : Set ℝ} {prec : ℝ → ℝ → Prop}
    {u v : ℝ} (hD : S.Def {x : Fin 1 → ℝ | x 0 ∈ D}) (huv : u < v)
    (hdense : ∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo u v → (D ∩ Ioo a b).Nonempty)
    (hω : IsOmegaOrder D prec) (hprec : S.Def {x : Fin 2 → ℝ | prec (x 0) (x 1)}) :
    Hyp S (Ioo u v) D prec (gField D prec) where
  isOpen_U := isOpen_Ioo
  ordConnected_U := ordConnected_Ioo
  nonempty_U := nonempty_Ioo.2 huv
  omega := hω
  dense a b hab hsub := by
    rw [inter_comm]
    exact hdense a b hab hsub
  g_mem c a b d hd := (gField_spec hω c a b d).2.2 hd
  interior_nonempty _ _ _ _ hab _ _ hed := interior_gField_nonempty hω hab hed
  def_D := hD
  def_prec := hprec
  def_graph := def_graph_gField hS hD hω hprec

end FHW
