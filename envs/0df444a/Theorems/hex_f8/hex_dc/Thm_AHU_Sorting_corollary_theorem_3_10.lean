-- Prove2me | Theorems.hex_f8.hex_dc.Thm_AHU_Sorting_corollary_theorem_3_10
-- name    : AHU.Sorting.corollary_theorem_3_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:56:24.144344+00:00
-- url     : https://prove2.me/theorems/f8dc9e49-9909-5bf3-9982-75019fa5a9b6
-- title:
--   Corollary to Theorem 3.10 — selecting the k-th smallest needs at least n − 1 comparisons, worst case and expected
-- statement:
--   Finding the $k$th smallest element in $S$, $\|S\|=n$, requires at least $n-1$ comparisons in either the expected or worst-case sense. For every decision tree $T$ that selects the $k$th smallest of $n$ distinct elements: (worst case) there is an input of $n$ distinct elements on which $T$ makes at least $n-1$ comparisons; and (expected) for every sequence $b$ of $n$ distinct elements and every probability distribution on the $n!$ permutations of $b$ used as inputs, the expected number of comparisons is at least $n-1$.
--
--   Differences from the source:
--   - generalization: expected number of comparisons (under the book's §3.5 assumption that all permutations are equally likely) → expected number under every probability distribution $w$ on the $n!$ permutations of $b$; reason: the book does not name the distribution for selection; the uniform distribution $w\equiv 1/n!$ is a special case and gives the expected depth $\sum_i p_i d_i$ of §3.5.
--   - encoding: the worst-case input → an arrangement of $0,\dots,n-1$ (a permutation of `Fin n`); the number of comparisons on an input → the depth of the leaf reached; reason: decision-tree model of §3.7; same instances.
--   - generalization: the trees of §3.7, in which no element is compared to itself (p. 100) → decision trees that may also compare an element with itself (such a comparison always branches right and adds nothing to $R_p$); reason: Lean convention of `AHU.Sorting.DecisionTree`; the book's trees are the special case with no self-comparison.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Corollary to Theorem 3.10, p. 101

import Mathlib
import Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree
import Definitions.hex_1f.hex_7a.Def_AHU_Sorting_Selects

namespace AHU.Sorting

/-- **Corollary to Theorem 3.10** (Aho–Hopcroft–Ullman 1974, p. 101). Finding the `k`th smallest
element in `S` (`‖S‖ = n`) requires at least `n − 1` comparisons in either the expected or the
worst-case sense: for every decision tree `T` that selects the `k`th smallest of `n` elements,
(worst case) some input (ordered as a permutation `π` of `{0, …, n-1}`) makes `T` perform at least
`n − 1` comparisons, and (expected) for every sequence `b` of `n` distinct elements and every
probability distribution `w` on its `n!` orders `b ∘ π`, the expected number of comparisons is at
least `n − 1`. -/
theorem corollary_theorem_3_10 {n : ℕ} (T : DecisionTree n (Fin n)) (k : ℕ) (hT : Selects T k) :
    (∃ π : Equiv.Perm (Fin n), n - 1 ≤ T.depthOn (fun i => π i)) ∧
    ∀ (α : Type) [LinearOrder α] (b : Fin n → α), Function.Injective b →
      ∀ w : Equiv.Perm (Fin n) → ℝ, (∀ π, 0 ≤ w π) → ∑ π, w π = 1 →
        (n : ℝ) - 1 ≤ ∑ π, w π * (T.depthOn (b ∘ ⇑π) : ℝ) := by sorry

end AHU.Sorting
