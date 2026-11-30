-- Prove2me | Theorems.hex_e8.hex_43.Thm_Formalism_L2_Th1_G_CurveKernelUnram_of
-- name    : Formalism.L2.Th1.G.CurveKernelUnram_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:07:46.284207+00:00
-- url     : https://prove2.me/theorems/e8438645-2d8c-5baf-8571-5b5a601d063c
-- title:
--   G: Curve Kernel Unram of
-- statement:
--   The G construction uses the Curve Kernel Unram of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/CurveKernelUnramOf.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/CurveKernelUnramOf.lean#L61-L68

import Definitions.hex_b4.hex_ff.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementU
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_3d.hex_fe.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveKernelUnramOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg xS)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (jetPair)
open WeierstrassCurveSeries

theorem Formalism.L2.Th1.G.CurveKernelUnram_of (hK : KernelTwo) : CurveKernelUnram := by sorry
