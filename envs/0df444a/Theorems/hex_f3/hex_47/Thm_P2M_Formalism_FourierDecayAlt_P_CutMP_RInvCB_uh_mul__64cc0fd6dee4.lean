-- Prove2me | Theorems.hex_f3.hex_47.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_uh_mul__64cc0fd6dee4
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_uh_mul__64cc0fd6dee4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:23.176714+00:00
-- url     : https://prove2.me/theorems/f347189c-3db2-5433-95ae-814ba968f5eb
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP RInv CB uh mul  64cc0fd6dee4: P2 M Formalism Fourier Decay Alt P Cut MP RInv CB uh mul  64cc0fd6dee4
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP RInv CB uh mul  64cc0fd6dee4 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP RInv CB uh mul  64cc0fd6dee4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L398-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L398-L405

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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_uh_mul__64cc0fd6dee4 {a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ha : a ∈ UH (Hpk k r))
    (hb : b ∈ UH (Hpk k r)) : a * b ∈ UH (Hpk k r) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«RInvCB».«uh_mul'» := P2M_Formalism_FourierDecayAlt_P_CutMP_RInvCB_uh_mul__64cc0fd6dee4
