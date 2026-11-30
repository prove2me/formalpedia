-- Prove2me | Theorems.hex_ea.hex_73.Thm_GlobalTheory_CMModel_normSq_natCast_add_sub_sqrtNegNat
-- name    : GlobalTheory.CMModel.normSq_natCast_add_sub_sqrtNegNat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:49:57.432629+00:00
-- url     : https://prove2.me/theorems/ea739190-57b4-570b-b558-bdf0e792d345
-- title:
--   CMModel: norm Sq nat Cast add sub sqrt Neg Nat
-- statement:
--   The CMModel construction uses the norm Sq nat Cast add sub sqrt Neg Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisStableTorsionFamilyKer.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisStableTorsionFamilyKer.lean#L22-L26

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_2d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqAddPrimeOddModThreeValuationOneStatement
import Definitions.hex_5a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableKerRepsAddSubStatement
import Definitions.hex_f8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisStableTorsionFamilyKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
open GlobalTheory GlobalTheory.CMModel

theorem GlobalTheory.CMModel.normSq_natCast_add_sub_sqrtNegNat (p a : ℕ) :
    Complex.normSq (((a : ℤ) : ℂ) + sqrtNegNat p) = ((a ^ 2 + p : ℕ) : ℝ) ∧
      Complex.normSq (((a : ℤ) : ℂ) - sqrtNegNat p) = ((a ^ 2 + p : ℕ) : ℝ) := by sorry
