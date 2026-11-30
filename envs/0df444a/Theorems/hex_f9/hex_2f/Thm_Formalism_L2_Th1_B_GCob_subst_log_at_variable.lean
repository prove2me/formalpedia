-- Prove2me | Theorems.hex_f9.hex_2f.Thm_Formalism_L2_Th1_B_GCob_subst_log_at_variable
-- name    : Formalism.L2.Th1.B.GCob.subst_log_at_variable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:16:56.857471+00:00
-- url     : https://prove2.me/theorems/f92fddf7-7e76-5dcf-a30f-ade2a6295eef
-- title:
--   GCob: subst log at variable
-- statement:
--   The GCob construction uses the subst log at variable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/AtVariableWeierstrassDerivative.lean#L162-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/AtVariableWeierstrassDerivative.lean#L162-L167

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.GCob
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob)
variable {K : Type} [Field K] [CharZero K]

theorem Formalism.L2.Th1.B.GCob.subst_log_at_variable (f : PowerSeries K) (x : Fin 2) {l : PowerSeries K}
    (hl : PowerSeries.constantCoeff l = 0) :
    MvPowerSeries.subst ![at1 (0 : Fin 2) l, at1 1 l] (at1 x f) =
      at1 x (PowerSeries.subst l f) := by sorry
