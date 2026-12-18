-- Prove2me | Theorems.hex_ef.hex_a5.Thm_CreativeOwnership_corollary_4
-- name    : CreativeOwnership.corollary_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:51.875587+00:00
-- url     : https://prove2.me/theorems/efa50b62-5fc7-5ed3-8849-1c7116b5eb88
-- title:
--   Corollary 4 — $g_{conv}$ is the minimal convex-valued generator
-- statement:
--   The convex hull generator $g_{conv}$ is a convex-valued generator on $\mathbb R^d$, and it is minimal among convex-valued generators: $g_{conv}(C) \subseteq g(C)$ for every convex-valued generator $g$ and every corpus $C \subseteq \mathbb R^d$.
--
--   Differences from the source:
--   - reading: a corpus is a (Borel measurable) subset of R^d and a generator maps corpora to corpora → a generator is a closure operator on all subsets of R^d (`ClosureOperator (Set (Creation d))`); reason: the paper applies g to sets it never shows to be Borel (p_g(C), conv(C)); a generator on Borel corpora extends to all subsets by g~(S) = ⋂{g(B) : B Borel, S ⊆ B}, which is again a closure operator, agrees with g on Borel corpora and keeps convex-valuedness
-- source:
--   arXiv:2602.12270v1, Corollary 4, p. 29 (PDF 29); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib
import Definitions.hex_3d.hex_0e.Def_CreativeOwnership_Core_Generator

namespace CreativeOwnership

/-- Corollary 4 (arXiv:2602.12270v1, p. 29): the convex hull generator is minimal among all
convex-valued generators on `ℝ^d`: it is itself a convex-valued generator, and
`g_conv(C) ⊆ g(C)` for every convex-valued generator `g` and every corpus `C`. -/
theorem corollary_4 {d : ℕ} :
    IsConvexValued (gConv (Creation d)) ∧
      ∀ g : Generator (Creation d), IsConvexValued g →
        ∀ C : Set (Creation d), gConv (Creation d) C ⊆ g C := by sorry

end CreativeOwnership
