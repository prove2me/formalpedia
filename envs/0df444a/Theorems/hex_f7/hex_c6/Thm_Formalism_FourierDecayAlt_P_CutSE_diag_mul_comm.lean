-- Prove2me | Theorems.hex_f7.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutSE_diag_mul_comm
-- name    : Formalism.FourierDecayAlt.P.CutSE.diag_mul_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:02:31.852688+00:00
-- url     : https://prove2.me/theorems/f7c6d85e-2d7e-5ba3-a45e-73effcbbfa6a
-- title:
--   Cut SE: diag mul comm
-- statement:
--   The Cut SE construction uses the diag mul comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SiteZeroMatrixEntry.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SiteZeroMatrixEntry.lean#L36-L39

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_9e.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SiteZeroMatrixEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutSE.diag_mul_comm (f : A) (X : Matrix (Fin 2) (Fin 2) A) (h : ∀ i j, Commute f (X i j)) :
    Matrix.diagonal (fun _ => f) * X = X * Matrix.diagonal (fun _ => f) := by sorry
