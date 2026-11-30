-- Prove2me | Theorems.hex_f7.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx7_det_abs
-- name    : Formalism.FourierDecayAlt.P.Mx7.det_abs
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T06:34:08.278689+00:00
-- url     : https://prove2.me/theorems/f70c2cc9-8e95-4a82-8d2b-56235d6f5642
-- title:
--   Mx7: det abs
-- statement:
--   The Mx7 construction uses the det abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightedSumDifferenceIdentity.lean#L871-L929
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightedSumDifferenceIdentity.lean#L871-L929

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_28.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingConstantEqNablaStar
import Definitions.hex_39.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightedSumDifferenceIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx7
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Finset Polynomial
variable {B : Type} [Ring B] [Algebra ℂ B]

theorem Formalism.FourierDecayAlt.P.Mx7.det_abs (τ0 τ1 i0 i1 i2 l0 l1 m0 m1 : B) (q0 q1 : ℂ)
    (h00 : τ0 * i0 = 1) (h00' : i0 * τ0 = 1) (h11 : τ1 * i1 = 1) (h11' : i1 * τ1 = 1)
    (hi : i0 * i1 = i1 * i0)
    (Y1 : l0 * τ1 = τ1 * l1) (Y1' : m1 * τ0 = τ0 * m0)
    (Y3 : m1 * l1 - l1 * m1 = q0 • (i0 * i1) - q1 • (i1 * i2)) :
    (q1 • i2 + τ1 * m1 * l1) * (τ0 * l0) - τ1 * l1 * (q0 • i1 + τ0 * m0 * l0) = 0 ∧
    (q1 • i2 + τ1 * m1 * l1) * τ0 - τ1 * l1 * (τ0 * m0) = algebraMap ℂ B q0 ∧
    τ1 * m1 * (τ0 * l0) - τ1 * (q0 • i1 + τ0 * m0 * l0) = -algebraMap ℂ B q0 ∧
    τ1 * m1 * τ0 - τ1 * (τ0 * m0) = 0 ∧
    (q0 • i1 + τ0 * m0 * l0) * (τ1 * m1) - τ0 * m0 * (q1 • i2 + τ1 * m1 * l1) = 0 ∧
    (q0 • i1 + τ0 * m0 * l0) * τ1 - τ0 * m0 * (τ1 * l1) = algebraMap ℂ B q0 ∧
    τ0 * l0 * (τ1 * m1) - τ0 * (q1 • i2 + τ1 * m1 * l1) = -algebraMap ℂ B q0 ∧
    τ0 * l0 * τ1 - τ0 * (τ1 * l1) = 0 := by sorry
