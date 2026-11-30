-- Prove2me | Theorems.hex_f8.hex_80.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_sumA
-- name    : Formalism.FourierDecayAlt.P.Qx6.stp_sumA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:38:41.041065+00:00
-- url     : https://prove2.me/theorems/f88005b5-e007-5237-9607-867082504198
-- title:
--   Qx6: stp sum A
-- statement:
--   The Qx6 construction uses the stp sum A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2095-L2098
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2095-L2098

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
variable {B : Type*} [Ring B] [Algebra ℂ B] {m : ℕ}

theorem Formalism.FourierDecayAlt.P.Qx6.stp_sumA (A X : B) (ε : Fin m → Fin m → ℂ) (s : Fin m → Fin m → ℂ) (y : Fin m → Fin m → B) (M : Fin m → Fin m → B) :
    (∑ w, ∑ x, ε w x • (A * y w x * M w x * X * (s w x • (1 : B)))) =
      A * (∑ w, ∑ x, (ε w x * s w x) • (y w x * M w x)) * X := by sorry
