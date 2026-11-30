-- Prove2me | Theorems.hex_e9.hex_e9.Thm_Formalism_FourierDecayAlt_P_B2x8_heisenberg_quadratic_dilation
-- name    : Formalism.FourierDecayAlt.P.B2x8.heisenberg_quadratic_dilation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T16:00:26.281336+00:00
-- url     : https://prove2.me/theorems/e9e94506-634f-47b3-8041-1ca070df3ef7
-- title:
--   B2x8: heisenberg quadratic dilation
-- statement:
--   The B2x8 construction uses the heisenberg quadratic dilation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L671-L679
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L671-L679

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B2x8
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r' : ℕ}

theorem Formalism.FourierDecayAlt.P.B2x8.heisenberg_quadratic_dilation (c : ℂ) (y : Fin (2 * r' + k + 1) → ℂ) (s : ℝ) :
    hb k r' (c • y) (‖c‖ ^ 2 * s) = ((‖c‖ ^ 2 : ℝ) : ℂ) * hb k r' y s := by sorry
