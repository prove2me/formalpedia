-- Prove2me | Theorems.hex_ff.hex_d2.Thm_Formalism_L2_Th1_E_shifted_points_integral
-- name    : Formalism.L2.Th1.E.shifted_points_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:56:45.911349+00:00
-- url     : https://prove2.me/theorems/ffd223dc-a9d2-4bb6-a5a3-3ebf63bda739
-- title:
--   E: shifted points integral
-- statement:
--   The E construction uses the shifted points integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/OneLtNormXOfInKernel.lean#L97-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/OneLtNormXOfInKernel.lean#L97-L144

import Definitions.hex_d0.hex_ec.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementS
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_97.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Taylor0ConstMul
import Definitions.hex_c2.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_OneLtNormXOfInKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Shift

theorem Formalism.L2.Th1.E.shifted_points_integral : ShiftPtsInt := by sorry
