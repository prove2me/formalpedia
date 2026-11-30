-- Prove2me | Theorems.hex_ea.hex_9a.Thm_GlobalTheory_CohenStructure_finite_quotient_of_pow_le
-- name    : GlobalTheory.CohenStructure.finite_quotient_of_pow_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T00:09:09.362815+00:00
-- url     : https://prove2.me/theorems/ea9a2069-d5e8-46a4-851c-01f0d94dfe29
-- title:
--   Cohen Structure: finite quotient of pow le
-- statement:
--   The Cohen Structure construction uses the finite quotient of pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CohenStructureFiniteOverNormalCompleteSubring.lean#L43-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CohenStructureFiniteOverNormalCompleteSubring.lean#L43-L71

import Mathlib
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_49.hex_d2.Def_ReciprocityTheory_AdicCompleteness_IsAdicCompleteComapConstantCoeff
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DvdOfForallSubMulMem
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GraphRingMono
import Definitions.hex_61.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDVROfClosedSubringPrincipal
import Definitions.hex_18.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegrallyClosedPowerSeries
import Definitions.hex_be.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSystemOfParametersInsert
import Definitions.hex_6e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CohenStructureFiniteOverNormalCompleteSubring
import Theorems.hex_80.hex_83.Thm_GlobalTheory_FormalIsogeny_finite_quotient_of_pow_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries
open GlobalTheory GlobalTheory.CohenStructure

theorem GlobalTheory.CohenStructure.finite_quotient_of_pow_le {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    [IsNoetherianRing S] {I J : Ideal S} (h : ∀ s : S, ∃ a : A, s - algebraMap A S a ∈ I) {N : ℕ}
    (hN : I ^ N ≤ J) : Module.Finite A (S ⧸ J) := by sorry
