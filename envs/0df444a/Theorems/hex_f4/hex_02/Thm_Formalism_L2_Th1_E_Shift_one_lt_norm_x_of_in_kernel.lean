-- Prove2me | Theorems.hex_f4.hex_02.Thm_Formalism_L2_Th1_E_Shift_one_lt_norm_x_of_in_kernel
-- name    : Formalism.L2.Th1.E.Shift.one_lt_norm_x_of_in_kernel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:48:28.429763+00:00
-- url     : https://prove2.me/theorems/f4029ed4-0b28-5318-b09e-b23b6a4aacad
-- title:
--   Shift: one lt norm x of in kernel
-- statement:
--   The Shift construction uses the one lt norm x of in kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/OneLtNormXOfInKernel.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/OneLtNormXOfInKernel.lean#L75-L78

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
open Formalism.L2.Th1.E.Shift
variable {K : Type} [NormedField K] (W : WeierstrassCurve K)

theorem Formalism.L2.Th1.E.Shift.one_lt_norm_x_of_in_kernel (R : W.toAffine.Point) (hR : R ≠ 0) (h : Formalism.ELL.InFormalGroupPoints R) : 1 < ‖px W R‖ := by sorry
