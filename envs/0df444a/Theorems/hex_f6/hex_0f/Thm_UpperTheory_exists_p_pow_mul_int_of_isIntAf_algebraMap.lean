-- Prove2me | Theorems.hex_f6.hex_0f.Thm_UpperTheory_exists_p_pow_mul_int_of_isIntAf_algebraMap
-- name    : UpperTheory.exists_p_pow_mul_int_of_isIntAf_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:31:38.916575+00:00
-- url     : https://prove2.me/theorems/f60fee25-7c11-5655-8d51-c287b20e6b35
-- title:
--   Upper Theory: exists p pow mul int of is Int Af algebra Map
-- statement:
--   The Upper Theory construction uses the exists p pow mul int of is Int Af algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsPPowMulIntOfIsIntAfAlgebraMap.lean#L7-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsPPowMulIntOfIsIntAfAlgebraMap.lean#L7-L39

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_64.hex_62.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsPPowMulIntOfIsIntAfAlgebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo UpperTheory.Gal.W2.Wit
open scoped TensorProduct

theorem UpperTheory.exists_p_pow_mul_int_of_isIntAf_algebraMap :
    ∀ (p : ℕ) [Fact p.Prime] (q : ℚ), IsIntAf (algebraMap ℚ (AfP p) q) → ∃ (r : ℕ) (z : ℤ), (p : ℚ) ^ r * q = z := by sorry
