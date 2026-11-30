-- Prove2me | Theorems.hex_fb.hex_46.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_jacobian_mul_log_jacobian
-- name    : Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.jacobian_mul_log_jacobian
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:15:48.013711+00:00
-- url     : https://prove2.me/theorems/fb468bc8-77d3-5fbd-9fc2-d07bf2f90ff3
-- title:
--   Lifted Coordinate Evaluation: jacobian mul log jacobian
-- statement:
--   The Lifted Coordinate Evaluation construction uses the jacobian mul log jacobian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L62-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L62-L74

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.jacobian_mul_log_jacobian {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd) (k i : Fin dd) :
    ∑ m, J2 Y.B.G k m * logJacobianTwoPoints Y m i = if k = i then 1 else 0 := by sorry
