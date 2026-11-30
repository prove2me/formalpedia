-- Prove2me | Theorems.hex_e1.hex_89.Thm_GlobalTheory_T_isIntegral_natCast_smul_of_mul_charpoly_coeff_int
-- name    : GlobalTheory.T.isIntegral_natCast_smul_of_mul_charpoly_coeff_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:49.61241+00:00
-- url     : https://prove2.me/theorems/e1890a46-8844-5c18-ac67-be1bc9ec2460
-- title:
--   T: is Integral nat Cast smul of mul charpoly coeff int
-- statement:
--   The T construction uses the is Integral nat Cast smul of mul charpoly coeff int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralSmulOfCharpolyCoeffMulIntStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralSmulOfCharpolyCoeffMulIntStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralSmulOfCharpolyCoeffMulInt
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralSmulOfCharpolyCoeffMulIntStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIntegral_natCast_smul_of_mul_charpoly_coeff_int : ∀ (A : Type) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] (x : A) (M : ℕ), (∀ i, ∃ a : ℤ, (M : ℚ) * (LinearMap.mulLeft ℚ x).charpoly.coeff i = a) → IsIntegral ℤ ((M : ℤ) • x) := by sorry
