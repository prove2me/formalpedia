-- Prove2me | Theorems.hex_e1.hex_3a.Thm_OptCorrEqEFG_T5_anyNash_inFIXP
-- name    : OptCorrEqEFG.T5.anyNash_inFIXP
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:10:35.063993+00:00
-- url     : https://prove2.me/theorems/e13a5566-2501-5202-9b53-fea09a64de76
-- title:
--   Any-Nash in extensive-form games is in FIXP
-- statement:
--   The membership half of Theorem 5.
--
--   Let **Any-Nash** be the search problem whose instances are finite extensive-form games with perfect recall, given in binary, and whose solutions are the vectors $(\tau(I)(a))$ of their behavioral Nash equilibria, indexed by the triples (player, information set, action) in lexicographic order. Then
--
--   $$
--   \text{Any-Nash}\in\mathrm{FIXP},
--   $$
--
--   that is, Any-Nash SL-reduces to the basic FIXP problem: from a game one computes in polynomial time a rational polytope $D$ and an algebraic circuit for a continuous map $F:D\to D$ whose fixed points give, coordinate by coordinate through rational affine maps, behavioral Nash equilibria of the game.
--
--   This is the membership half of the FIXP-completeness of Any-Nash (Theorem 5 of Cheval et al.). The paper proves it with a Nash-type map on behavioral profiles (p. 54).
--
--   **Formalization Note.** `FixpReciprocal.InFIXP` and SL-reductions are the published definitions (polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime` for the fixed encodings).
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Theorem 5 (p. 7; restated pp. 19, 52), Section 6.2 and Appendix H.2 (pp. 52-56)

import Mathlib
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
import Definitions.hex_58.hex_a4.Def_FixpReciprocal_FIXPComplete

set_option autoImplicit false

theorem OptCorrEqEFG.T5.anyNash_inFIXP : FixpReciprocal.InFIXP OptCorrEqEFG.anyNash := by sorry
