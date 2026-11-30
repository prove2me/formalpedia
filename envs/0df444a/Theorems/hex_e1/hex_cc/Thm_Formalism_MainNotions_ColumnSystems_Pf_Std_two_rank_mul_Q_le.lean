-- Prove2me | Theorems.hex_e1.hex_cc.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_two_rank_mul_Q_le
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Std.two_rank_mul_Q_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:17:26.330463+00:00
-- url     : https://prove2.me/theorems/e1cc8050-724c-4dc5-8d5d-1ca0d56e3bc7
-- title:
--   Std: two rank mul Q le
-- statement:
--   The Std construction uses the two rank mul Q le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L157-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeAlternative.lean#L157-L164

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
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
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.Std.two_rank_mul_Q_le (hH : 1 ≤ H) (h : Std C0 Cde CE1 CE2 H X) : 2 * (X.k * X.Q) ≤ X.b' := by sorry
