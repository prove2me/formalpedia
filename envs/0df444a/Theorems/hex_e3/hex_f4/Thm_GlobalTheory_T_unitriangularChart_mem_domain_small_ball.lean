-- Prove2me | Theorems.hex_e3.hex_f4.Thm_GlobalTheory_T_unitriangularChart_mem_domain_small_ball
-- name    : GlobalTheory.T.unitriangularChart_mem_domain_small_ball
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:41:28.699462+00:00
-- url     : https://prove2.me/theorems/e3f423f6-6740-5fda-9180-f4e46578989f
-- title:
--   T: unitriangular Chart mem domain small ball
-- statement:
--   The T construction uses the unitriangular Chart mem domain small ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitriangularChartMemDomainSmallBallStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitriangularChartMemDomainSmallBallStatement.lean#L7-L8

import Mathlib
import Definitions.hex_58.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitriangularChartMemDomainSmallBall
import Mathlib
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitriangularChartMemDomainSmallBallStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitriangularChart_mem_domain_small_ball : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x : Frame X.Ψ r) (z : ReciprocityTheory.L2DbarEstimates.V (nd X)), IsOrth X x → ‖z‖ ≤ 1 / (100 * (r : ℝ) ^ 2) → cpt X x z ∈ X.dom := by sorry
