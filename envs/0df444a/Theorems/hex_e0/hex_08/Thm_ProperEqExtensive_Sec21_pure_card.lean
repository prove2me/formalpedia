-- Prove2me | Theorems.hex_e0.hex_08.Thm_ProperEqExtensive_Sec21_pure_card
-- name    : ProperEqExtensive.Sec21.pure_card
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:48:59.277488+00:00
-- url     : https://prove2.me/theorems/e00810c6-1596-5de0-9cfe-ea8c19dfc129
-- title:
--   Number of pure sequence-form strategies: $1\le|S|\le2^{d}$
-- statement:
--   Let $X\subset\mathbb R^{\Sigma}$ be the sequence-form polytope of a tree-form decision problem with $d=|\Sigma|$ sequences, and let $S$ be its set of pure strategies, the $0/1$ points of $X$. Then
--
--   $$1\le|S|\le2^{d}.$$
--
--   In particular there is always at least one pure strategy. The normal form of an extensive-form game, whose pure strategies are $S$, can be exponentially large in the size of the game tree but is at most single-exponential. The gap between the compact sequence form ($d$ coordinates) and the normal form ($|S|$ pure strategies) is the reason Section 2.1 works with polytope games instead of the induced normal-form game.
--
--   **Formalization Note** $S$ is `TFDP.pure`, the image of the Boolean vectors whose $0/1$ indicator lies in `TFDP.seqPoly`, and $d$ is `T.m`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, pp. 4-5 (PDF pp. 6-7): pure strategies as 0/1 points of the sequence-form polytope; size of the induced normal form.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem pure_card (T : TFDP) : 0 < T.pure.card ∧ T.pure.card ≤ 2 ^ T.m := by sorry

end ProperEqExtensive.Sec21
