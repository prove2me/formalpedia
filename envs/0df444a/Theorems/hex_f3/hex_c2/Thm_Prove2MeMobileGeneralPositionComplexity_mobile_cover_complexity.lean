-- Prove2me | Theorems.hex_f3.hex_c2.Thm_Prove2MeMobileGeneralPositionComplexity_mobile_cover_complexity
-- name    : Prove2MeMobileGeneralPositionComplexity.mobile_cover_complexity
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:02.000222+00:00
-- url     : https://prove2.me/theorems/f3c2e61d-9a07-51f3-a3fa-63f4585c470f
-- title:
--   Threshold, prescribed start and completely mobile variants
-- statement:
--   Each of the three binary languages is PSPACE-complete under polynomial-time many-one reductions on diameter-two graphs with more than half of the vertices universal. [Original source](https://arxiv.org/html/2501.19385v5#S6) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/mobile-general-position-complexity/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/mobile-general-position-complexity/AUDIT.md)
-- source:
--   Klavžar and coauthors, Traversing a graph in general position, conclusions; General Position survey §6, https://arxiv.org/html/2501.19385v5#S6

import Definitions.hex_1b.hex_f0.Def_Prove2MeMobileGeneralPositionComplexity

open Prove2MeMobileGeneralPositionComplexity

open scoped BigOperators

theorem Prove2MeMobileGeneralPositionComplexity.mobile_cover_complexity :
    PSPACEComplete thresholdLanguage ∧ PSPACEComplete startLanguage ∧
    PSPACEComplete labelledLanguage := by sorry
