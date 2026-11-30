-- Prove2me | Theorems.hex_ff.hex_6f.Thm_GlobalTheory_CMModel_prod_derivWeierstrassP_kerReps_pow_four_mul
-- name    : GlobalTheory.CMModel.prod_derivWeierstrassP_kerReps_pow_four_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:57:01.391228+00:00
-- url     : https://prove2.me/theorems/ff6f9a69-e1db-5ec7-b612-4783526bdf8a
-- title:
--   CMModel: prod deriv Weierstrass P ker Reps pow four mul
-- statement:
--   The CMModel construction uses the prod deriv Weierstrass P ker Reps pow four mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDerivWeierstrassPKerRepsPowFourMul.lean#L14-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDerivWeierstrassPKerRepsPowFourMul.lean#L14-L84

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_b3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDerivWeierstrassPHalfPeriodsDiscriminantStatement
import Definitions.hex_51.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotMemHalfLatticeOfOddMultiplierStatement
import Definitions.hex_0a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivWeierstrassPMulProdTranslateKernelStatement
import Definitions.hex_75.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPKerRepsPowFourMul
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

theorem GlobalTheory.CMModel.prod_derivWeierstrassP_kerReps_pow_four_mul :
    ∀ (L : PeriodPair) (α : ℂ) (S : Finset ℂ), α ≠ 0 → MulStable L α → IsKerReps L α S →
      Even S.card →
      (∏ t ∈ S, L.derivWeierstrassP t) ^ 4 * α ^ 12 = (latticeCurve L).Δ ^ S.card := by sorry
