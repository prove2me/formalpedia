-- Prove2me | Theorems.hex_e1.hex_4a.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_norm_dLR_const_le
-- name    : Formalism.FourierDecayAlt.P.CutMP.ER.norm_dLR_const_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:30:03.085659+00:00
-- url     : https://prove2.me/theorems/e14a03d0-66bc-586b-b1a4-304dae66f813
-- title:
--   ER: norm d LR const le
-- statement:
--   The ER construction uses the norm d LR const le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCap.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCap.lean#L38-L39

import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Definitions.hex_7e.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.ER.norm_dLR_const_le (a : E) (u v : List (B.Mat k r)) (g : B.Mat k r) : ‖B.dLR u v (fun _ => a) g‖ ≤ ‖a‖ := by sorry
