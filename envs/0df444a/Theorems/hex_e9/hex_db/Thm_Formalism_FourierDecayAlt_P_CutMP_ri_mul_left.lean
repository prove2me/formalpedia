-- Prove2me | Theorems.hex_e9.hex_db.Thm_Formalism_FourierDecayAlt_P_CutMP_ri_mul_left
-- name    : Formalism.FourierDecayAlt.P.CutMP.ri_mul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:34:07.027301+00:00
-- url     : https://prove2.me/theorems/e9db9b6c-6de4-55de-9356-601207dfe362
-- title:
--   Cut MP: ri mul left
-- statement:
--   The Cut MP construction uses the ri mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPRealInv.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPRealInv.lean#L28-L34

import Definitions.hex_5c.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpP
import Definitions.hex_00.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatQMinOp
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPRealInv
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
open NumberField Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.ri_mul_left {a : ℕ} {P : Q.Mx k r → ℂ} (c : ℂ) (h : U.IsPolyDeg a P) :
    U.IsPolyDeg a (fun g => c * P g) := by sorry
