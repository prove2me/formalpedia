-- Prove2me | Theorems.hex_f5.hex_28.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_besselModelTransportMatrix_mul_right
-- name    : Formalism.FourierDecayAlt.P.CutMP.RInvCB.besselModelTransportMatrix_mul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:01:49.397247+00:00
-- url     : https://prove2.me/theorems/f528cc4c-4d24-5aa8-bf68-ed2bb6471d27
-- title:
--   RInv CB: bessel Model Transport Matrix mul right
-- statement:
--   The RInv CB construction uses the bessel Model Transport Matrix mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L288-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L288-L294

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RInvCB
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.RInvCB.besselModelTransportMatrix_mul_right (z : Fin (2 * r + k + 1) → ℂ) (g S : Q.Mx k r) :
    A0 k r z (g * S) = fun p => A0 k r z g p ᵥ* S := by sorry
