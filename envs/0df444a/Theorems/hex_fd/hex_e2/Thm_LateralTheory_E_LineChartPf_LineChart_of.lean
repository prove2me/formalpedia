-- Prove2me | Theorems.hex_fd.hex_e2.Thm_LateralTheory_E_LineChartPf_LineChart_of
-- name    : LateralTheory.E.LineChartPf.LineChart_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:09:21.496129+00:00
-- url     : https://prove2.me/theorems/fde2185e-898f-58b3-9b95-a194061b8d8c
-- title:
--   Line Chart Pf: Line Chart of
-- statement:
--   The Line Chart Pf construction uses the Line Chart of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineChartPf.lean#L45-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineChartPf.lean#L45-L63

import Definitions.hex_10.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleEmbedding_EmbedOfLines
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c0.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_LineChartPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut
open LateralTheory LateralTheory.E LateralTheory.E.LineChartPf
attribute [local instance] MvPolynomial.gradedAlgebra

theorem LateralTheory.E.LineChartPf.LineChart_of : LateralTheory.E.EmbedPf.LineChart := by sorry
