-- Prove2me | Theorems.hex_fe.hex_eb.Thm_GlobalTheory_LineFormModel_downP_eq_baseT
-- name    : GlobalTheory.LineFormModel.downP_eq_baseT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:51.71262+00:00
-- url     : https://prove2.me/theorems/feebfbbc-8c5f-5371-810f-caf6404a5d9e
-- title:
--   Line Form Model: down P eq base T
-- statement:
--   The Line Form Model construction uses the down P eq base T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ChernFormSecondChernClass.lean#L95-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ChernFormSecondChernClass.lean#L95-L112

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapRAevalIsHomogeneousFiveVars
import Definitions.hex_fc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcMeasUniv
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_6c.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConstantOneMemNonvanishing_2c1d0ce2c167870e
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernFormSecondChernClass
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CovTest.SwapLine
open GlobalTheory.LineForm
open GlobalTheory GlobalTheory.LineFormModel

theorem GlobalTheory.LineFormModel.downP_eq_baseT (d : ℕ) (R : ℕ → MvPolynomial (Fin 2) ℝ) (A a b : ℝ) :
    aeval ![A, a, b, a * b] (downP (idx d) expo (coefW R)) = aeval ![a + b, a * b, A] (baseT d R) := by sorry
