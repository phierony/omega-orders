import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Baire category and a Kuratowski–Ulam lemma

Blueprint chapter `chap:ku` (`blueprint/src/chapters/kuratowski-ulam.tex`).

The fibre of `A ⊆ ℝ^(Option α)` over `x ∈ ℝ^α` is `{t | Option.elim' t x ∈ A}`.
-/

namespace FHW

open Set

variable {α : Type*} [Finite α]

/-- Lemma `lem:ku-closed`: for a closed set `F ⊆ ℝ^(Option α)` with empty interior and `q < q'`,
the set of `x` whose fibre contains `(q, q')` is closed and nowhere dense. -/
theorem isNowhereDense_setOf_forall_mem_Ioo {F : Set (Option α → ℝ)} (hF : IsClosed F)
    (hint : interior F = ∅) {q q' : ℝ} (hqq' : q < q') :
    IsClosed {x : α → ℝ | ∀ t ∈ Ioo q q', Option.elim' t x ∈ F} ∧
      IsNowhereDense {x : α → ℝ | ∀ t ∈ Ioo q q', Option.elim' t x ∈ F} := by
  sorry

/-- Lemma `lem:ku` (Kuratowski–Ulam for `F_σ` sets, [FHW, Fact 2.1]): if `A = ⋃ n, F n` with
`F n` closed has empty interior, then the set of `x` whose fibre `A_x` has nonempty interior is
meagre. -/
theorem isMeagre_setOf_interior_fibre_nonempty {A : Set (Option α → ℝ)}
    (F : ℕ → Set (Option α → ℝ)) (hF : ∀ n, IsClosed (F n)) (hA : A = ⋃ n, F n)
    (hint : interior A = ∅) :
    IsMeagre {x : α → ℝ | (interior {t : ℝ | Option.elim' t x ∈ A}).Nonempty} := by
  sorry

/-- Lemma `lem:baire-open`: in a nonempty open set `V`, there is a point lying in each of
countably many open sets `O j` whose closures contain `V`, and outside a given meagre set. -/
theorem exists_mem_iInter_not_mem_of_isMeagre {V : Set (α → ℝ)} (hV : IsOpen V)
    (hV_ne : V.Nonempty) {J : Type*} [Countable J] (O : J → Set (α → ℝ))
    (hO : ∀ j, IsOpen (O j)) (hVO : ∀ j, V ⊆ closure (O j)) {M : Set (α → ℝ)}
    (hM : IsMeagre M) : ∃ x ∈ V, (∀ j, x ∈ O j) ∧ x ∉ M := by
  sorry

end FHW
