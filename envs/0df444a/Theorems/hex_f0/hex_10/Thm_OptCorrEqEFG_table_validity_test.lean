-- Prove2me | Theorems.hex_f0.hex_10.Thm_OptCorrEqEFG_table_validity_test
-- name    : OptCorrEqEFG.table_validity_test
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:40:45.314151+00:00
-- url     : https://prove2.me/theorems/f010f9dc-6951-5c11-b274-e6f8abd68033
-- title:
--   Polynomial-time validity check for a game with perfect recall
-- statement:
--   There is a polynomial-time test on the working tables of a threshold instance such that
--   $$
--   \operatorname{ok}(d)=1\iff \operatorname{asThreshold}(d)\text{ is valid}.
--   $$
--   Validity includes correctly sized player and objective tables, a well-formed labelled tree and perfect recall at every information set.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, https://arxiv.org/abs/2507.11509v2, Section 2, Appendix A.1, and Appendix H.1, equations (34)–(40). The concrete serialization is the mission’s EFGData and ThrData encoding.

import Definitions.hex_b4.hex_6a.Def_OptCorrEqEFG_GameTables
open OptCorrEqEFG OptCorrEqEFG.GameTables Turing.MultiTapeTM

theorem OptCorrEqEFG.table_validity_test :
    ∃ ok : Data → Bool, ComputableTidilyInPolyTime ok encData encBool ∧
      ∀ d : Data, ok d = true ↔ (asThreshold d).Valid := by sorry
