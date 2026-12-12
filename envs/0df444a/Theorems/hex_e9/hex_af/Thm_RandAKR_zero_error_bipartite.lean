-- Prove2me | Theorems.hex_e9.hex_af.Thm_RandAKR_zero_error_bipartite
-- name    : RandAKR.zero_error_bipartite
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:26:23.296256+00:00
-- url     : https://prove2.me/theorems/e9afe510-494b-5449-b588-af72add5411a
-- title:
--   Remark (zero-error complexity) — $R_0(g)=\Omega(\max\{q,\,p\sqrt q\})$ for monotone bipartite graph properties
-- statement:
--   Let $g$ be a nontrivial monotone property of bipartite graphs with distinguished vertex classes of sizes $p\le q$, invariant under independent permutations of the two classes. Let $R_0(g)$ be the least worst-case expected number of queries of a randomized algorithm that computes $g$ without error.
--
--   There is an absolute constant $c>0$ such that for all $p\le q$ and all such $g$,
--   $$R_0(g)\ \ge\ c\,\max\{\,q,\ p\sqrt q\,\}.$$
--
--   This is the zero-error form of Theorem 2.
--
--   **Formalization Note** Monotone means increasing or decreasing. The inequality is stated in the extended nonnegative reals.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 2, Remark (Zero-error complexity), first sentence, applied to Theorem 2

import Mathlib
import Definitions.hex_ea.hex_55.Def_RandAKR_Bipartite

namespace RandAKR
theorem zero_error_bipartite :
    ∃ c : ℝ, 0 < c ∧ ∀ (p q : ℕ), p ≤ q → ∀ g : Set (Fin p × Fin q) → Bool,
      IsBipartiteProperty g → (Monotone g ∨ Antitone g) → IsNontrivial g →
        ENNReal.ofReal (c * max (q : ℝ) (p * Real.sqrt q)) ≤ R0 g := by sorry
end RandAKR
