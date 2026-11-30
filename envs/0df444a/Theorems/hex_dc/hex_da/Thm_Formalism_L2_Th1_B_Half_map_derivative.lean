-- Prove2me | Theorems.hex_dc.hex_da.Thm_Formalism_L2_Th1_B_Half_map_derivative
-- name    : Formalism.L2.Th1.B.Half.map_derivative
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:42:58.034055+00:00
-- url     : https://prove2.me/theorems/dcdabae8-67b2-5ab1-a824-0e1264ffb2e8
-- title:
--   Half: map derivative
-- statement:
--   The Half construction uses the map derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/NormXLeOneOfNotInKernel.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/NormXLeOneOfNotInKernel.lean#L96-L100

import Mathlib
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_74.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementJ
import Definitions.hex_01.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NormXLeOneOfNotInKernel
import Theorems.hex_e1.hex_02.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_map_derivative
import Theorems.hex_25.hex_0d.Thm_Formalism_L2_Th1_A_More_map_derivative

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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Half
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW px IntCurve)
open Formalism.L2.Th1.C (wpShift HasSecondLogDeriv)
open Formalism.ELL (InFormalGroupPoints)
variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K')

theorem Formalism.L2.Th1.B.Half.map_derivative (f : PowerSeries K) :
    PowerSeries.map φ (PowerSeries.derivative K f) =
      PowerSeries.derivative K' (PowerSeries.map φ f) := by sorry
