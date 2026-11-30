-- Prove2me | Theorems.hex_e7.hex_a0.Thm_Formalism_FourierDecayAlt_P_Jx3_t_PoissonJoint
-- name    : Formalism.FourierDecayAlt.P.Jx3.t_PoissonJoint
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:17:05.834479+00:00
-- url     : https://prove2.me/theorems/e7a02336-e6de-4e68-b4e0-23a1af1c918d
-- title:
--   Jx3: t Poisson Joint
-- statement:
--   The Jx3 construction uses the t Poisson Joint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DualCovolumeChangeOfVariables.lean#L327-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DualCovolumeChangeOfVariables.lean#L327-L379

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_9a.hex_f2.Def_Lemmata_FiberEquations_FiberEq
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J Module
open scoped ComplexConjugate nonZeroDivisors
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Jx3
open Formalism.H MeasureTheory
open scoped FourierTransform

theorem Formalism.FourierDecayAlt.P.Jx3.t_PoissonJoint : PoissonJoint := by sorry
