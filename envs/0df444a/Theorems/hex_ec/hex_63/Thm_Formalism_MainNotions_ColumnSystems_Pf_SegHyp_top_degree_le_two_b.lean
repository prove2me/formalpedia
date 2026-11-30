-- Prove2me | Theorems.hex_ec.hex_63.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_top_degree_le_two_b
-- name    : Formalism.MainNotions.ColumnSystems.Pf.SegHyp.top_degree_le_two_b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:52:21.38305+00:00
-- url     : https://prove2.me/theorems/ec632e5d-b2b7-412c-b6f4-f8ec303b8d22
-- title:
--   Seg Hyp: top degree le two b
-- statement:
--   The Seg Hyp construction uses the top degree le two b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean#L68-L73

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ}
variable {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}

theorem Formalism.MainNotions.ColumnSystems.Pf.SegHyp.top_degree_le_two_b (H : SegHyp p S b' de be aS Q) (i : Fin s) : (S.bTop i : ℝ) ≤ 2 * b' := by sorry
