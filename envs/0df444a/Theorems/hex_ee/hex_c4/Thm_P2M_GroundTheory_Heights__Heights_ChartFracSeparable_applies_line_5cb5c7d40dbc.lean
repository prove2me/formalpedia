-- Prove2me | Theorems.hex_ee.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_ChartFracSeparable_applies_line_5cb5c7d40dbc
-- name    : P2M_GroundTheory_Heights__Heights_ChartFracSeparable_applies_line_5cb5c7d40dbc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:22:26.030005+00:00
-- url     : https://prove2.me/theorems/eec45f2c-1343-5fe3-be61-aa0da2d61605
-- title:
--   P2 M Ground Theory Heights  Heights Chart Frac Separable applies line 5cb5c7d40dbc: P2 M Ground Theory Heights  Heights Chart Frac Separable applies line 5cb5c7d40dbc
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Frac Separable applies line 5cb5c7d40dbc construction uses the P2 M Ground Theory Heights  Heights Chart Frac Separable applies line 5cb5c7d40dbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/InhabitedChartFracSeparable.lean#L64-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/InhabitedChartFracSeparable.lean#L64-L77

import Mathlib
import Definitions.hex_e4.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Assembly
import Definitions.hex_00.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PIncIdealBelow
import Definitions.hex_1a.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartLocDomain
import Definitions.hex_ad.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartKernel
import Definitions.hex_80.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartIncDomain
import Definitions.hex_de.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartNormSep
import Definitions.hex_a2.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_InhabitedChartFracSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial LineChowForm SectionLine
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open ChartFracSeparableInhabited

theorem P2M_GroundTheory_Heights__Heights_ChartFracSeparable_applies_line_5cb5c7d40dbc (h : ChartFracSeparable.Statement) (F : Type) [Field F] [PerfectField F]
    (p : Ideal (MvPolynomial (Fin 1 × Fin 2) F)) [p.IsPrime] :
    letI := FractionRing.liftAlgebra (Localization.AtPrime p)
      (FractionRing (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p))
    Algebra.IsSeparable (FractionRing (Localization.AtPrime p))
      (FractionRing (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartFracSeparable».«applies_line» := P2M_GroundTheory_Heights__Heights_ChartFracSeparable_applies_line_5cb5c7d40dbc
