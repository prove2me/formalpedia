-- Prove2me | Theorems.hex_f7.hex_8a.Thm_Formalism_FourierDecayAlt_P_PBH_lift_vector_zero_block
-- name    : Formalism.FourierDecayAlt.P.PBH.lift_vector_zero_block
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:17:28.007333+00:00
-- url     : https://prove2.me/theorems/f78ac531-d550-48b0-b7ac-58308a2f1ec2
-- title:
--   PBH: lift vector zero block
-- statement:
--   The PBH construction uses the lift vector zero block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftVectorZeroBlock.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftVectorZeroBlock.lean#L53-L62

import Definitions.hex_84.hex_55.Def_Formalism_HermitianCurvature_StatementHeads
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_9f.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftVectorZeroBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.lift_vector_zero_block {z : Fin (2 * ρ + k + 1) → ℂ} (hz : inWb k ρ z) : liftVec k ρ 0 (blk0 z) = z := by sorry
