-- Prove2me | Theorems.hex_fd.hex_66.Thm_UpperTheory_exists_p_pow_smul_eq_of_mem_completedLattice
-- name    : UpperTheory.exists_p_pow_smul_eq_of_mem_completedLattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:27:01.630801+00:00
-- url     : https://prove2.me/theorems/fd66ce5e-e898-506c-bf5e-d7ab66d7ac28
-- title:
--   Upper Theory: exists p pow smul eq of mem completed Lattice
-- statement:
--   The Upper Theory construction uses the exists p pow smul eq of mem completed Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsPPowSmulEqOfMemCompletedLattice.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsPPowSmulEqOfMemCompletedLattice.lean#L8-L38

import Definitions.hex_50.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_WitSys
import Definitions.hex_64.hex_62.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsPPowMulIntOfIsIntAfAlgebraMap
import Definitions.hex_64.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmul
import Definitions.hex_9f.hex_54.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsPPowSmulEqOfMemCompletedLattice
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

theorem UpperTheory.exists_p_pow_smul_eq_of_mem_completedLattice :
    ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (w : VQ D), (1 : AfP p) ⊗ₜ[ℚ] w ∈ LaHat D → ∃ (r : ℕ) (a : D.La), p ^ r • w = (1 : ℚ) ⊗ₜ[ℤ] a := by sorry
