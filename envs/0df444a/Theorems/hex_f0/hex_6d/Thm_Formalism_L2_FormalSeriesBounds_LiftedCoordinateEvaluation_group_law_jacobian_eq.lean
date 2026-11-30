-- Prove2me | Theorems.hex_f0.hex_6d.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_group_law_jacobian_eq
-- name    : Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.group_law_jacobian_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:18:19.216134+00:00
-- url     : https://prove2.me/theorems/f06da40d-1fb5-46cd-9b83-9ecae7d8f26d
-- title:
--   Lifted Coordinate Evaluation: group law jacobian eq
-- statement:
--   The Lifted Coordinate Evaluation construction uses the group law jacobian eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L39-L47

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv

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

theorem Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.group_law_jacobian_eq (G : FGLaw C dd) (k i : Fin dd) :
    J2 G k i = ev (n := 2) ![P0, 0] (pderiv C ((1 : Fin 2), i) (G.F k)) := by sorry
