-- Prove2me | Theorems.hex_e8.hex_cf.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_gauge
-- name    : Formalism.FourierDecayAlt.P.Qx6.stp_gauge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:58:44.032538+00:00
-- url     : https://prove2.me/theorems/e8cff2d1-d28c-519f-bd56-3ac5fdee2ddd
-- title:
--   Qx6: stp gauge
-- statement:
--   The Qx6 construction uses the stp gauge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2100-L2140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L2100-L2140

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

theorem Formalism.FourierDecayAlt.P.Qx6.stp_gauge (G P Pb C Ci Cb Cbi t00 t01 t10 t11 : B) (Y s : ℂ)
    (hP : P * G = G * (P + s • 1)) (hPb : Pb * G = G * (Pb + s • 1))
    (gC : Commute G C) (gCi : Commute G Ci) (gCb : Commute G Cb) (gCbi : Commute G Cbi)
    (g00 : Commute G t00) (g01 : Commute G t01) (g10 : Commute G t10) (g11 : Commute G t11)
    (c00 : Commute C t00) (c10 : Commute C t10) (ci01 : Commute Ci t01) (ci11 : Commute Ci t11)
    (cPb : Commute C Pb) (cCbi : Commute C Cbi) (cCb : Commute C Cb) (ciCbi : Commute Ci Cbi) :
    G * (((Y - s) • 1 - Pb) * t00 * ((Y + s) • 1 + P) + Cbi * t10 * ((Y + s) • 1 + P) +
        ((Y - s) • 1 - Pb) * Ci * t01 + Ci * Cbi * t11) =
      ((Y • 1 - Pb) * (t00 * (Y • 1 + P) + t01 * Ci) + Cbi * (t10 * (Y • 1 + P) + t11 * Ci)) * G ∧
    G * -(C * (((Y - s) • 1 - Pb) * t00 + Cbi * t10)) =
      ((Y • 1 - Pb) * (t00 * -C + t01 * 0) + Cbi * (t10 * -C + t11 * 0)) * G ∧
    G * -(Cb * (t00 * ((Y + s) • 1 + P) + Ci * t01)) =
      (-Cb * (t00 * (Y • 1 + P) + t01 * Ci) + 0 * (t10 * (Y • 1 + P) + t11 * Ci)) * G ∧
    G * (C * (Cb * t00)) = (-Cb * (t00 * -C + t01 * 0) + 0 * (t10 * -C + t11 * 0)) * G := by sorry
