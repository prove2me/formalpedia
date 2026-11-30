-- Prove2me | Theorems.hex_e6.hex_3d.Thm_GlobalTheory_RightDerivSmooth_hasDerivAt_mul_exp
-- name    : GlobalTheory.RightDerivSmooth.hasDerivAt_mul_exp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:39:51.391791+00:00
-- url     : https://prove2.me/theorems/e63d7717-350f-5e68-9b80-c30c76c2c3bb
-- title:
--   Right Deriv Smooth: has Deriv At mul exp
-- statement:
--   The Right Deriv Smooth construction uses the has Deriv At mul exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RightDerivativeSmoothOnIndefiniteUnitaryGroup.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RightDerivativeSmoothOnIndefiniteUnitaryGroup.lean#L74-L78

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_29.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightDerivativeSmoothOnIndefiniteUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped ContDiff
open scoped Nat Topology
noncomputable section
open GlobalTheory GlobalTheory.RightDerivSmooth
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.RightDerivSmooth.hasDerivAt_mul_exp (g X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => g * NormedSpace.exp ((t : ℂ) • X)) (g * X) 0 := by sorry
