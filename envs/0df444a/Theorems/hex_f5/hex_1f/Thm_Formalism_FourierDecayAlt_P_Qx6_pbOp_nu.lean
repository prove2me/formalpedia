-- Prove2me | Theorems.hex_f5.hex_1f.Thm_Formalism_FourierDecayAlt_P_Qx6_pbOp_nu
-- name    : Formalism.FourierDecayAlt.P.Qx6.pbOp_nu
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:11:43.889756+00:00
-- url     : https://prove2.me/theorems/f51f87eb-bd20-56fe-b3bd-4d1e4403700c
-- title:
--   Qx6: pb Op nu
-- statement:
--   The Qx6 construction uses the pb Op nu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L637-L647
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L637-L647

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.Qx6.pbOp_nu (l : Fin r) {c : Fin r → ℂ} (hc : c ∈ OmX r) :
    pbOp l (fun x : Fin r → ℂ => ((‖x l‖ ^ 1 : ℝ) : ℂ)) c = (1 / 2 : ℂ) * ((‖c l‖ ^ 1 : ℝ) : ℂ) := by sorry
