-- Prove2me | Theorems.hex_ea.hex_4f.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_herm_uh
-- name    : Formalism.FourierDecayAlt.P.CutMP.RInvCB.herm_uh
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:02:02.307378+00:00
-- url     : https://prove2.me/theorems/ea4fe6b7-16d0-5c21-8a07-2d1273e44c1e
-- title:
--   RInv CB: herm uh
-- statement:
--   The RInv CB construction uses the herm uh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L417-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L417-L425

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_93.hex_5b.Thm_Formalism_FourierDecayAlt_P_Qx2_herm_uh
import Theorems.hex_8f.hex_77.Thm_Formalism_FourierDecayAlt_Q_TInvW_herm_uh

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

theorem Formalism.FourierDecayAlt.P.CutMP.RInvCB.herm_uh {A : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hA : A ∈ UH (Hpk k r))
    (v w : Fin (2 * r + k + 1) → ℂ) : herm (Hpk k r) (A *ᵥ v) w = herm (Hpk k r) v (A⁻¹ *ᵥ w) := by sorry
