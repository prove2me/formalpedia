-- Prove2me | Theorems.hex_e7.hex_b1.Thm_GlobalTheory_CMModel_TorsMemVal_mem_of_isIntegral
-- name    : GlobalTheory.CMModel.TorsMemVal.mem_of_isIntegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:06:12.60031+00:00
-- url     : https://prove2.me/theorems/e7b18ee1-bb9f-58f2-a208-224c185a1941
-- title:
--   Tors Mem Val: mem of is Integral
-- statement:
--   The Tors Mem Val construction uses the mem of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionWeierstrassPMemValuationSubring.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionWeierstrassPMemValuationSubring.lean#L12-L15

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_ef.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralWeierstrassPTorsionNonrealMultiplier
import Definitions.hex_63.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionWeierstrassPMemValuationSubring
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
open GlobalTheory GlobalTheory.CMModel GlobalTheory.CMModel.TorsMemVal

theorem GlobalTheory.CMModel.TorsMemVal.mem_of_isIntegral (V : ValuationSubring ℂ) {x : ℂ} (hx : IsIntegral ℤ x) : x ∈ V := by sorry
