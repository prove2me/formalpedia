-- Prove2me | Theorems.hex_e0.hex_a1.Thm_GlobalTheory_CMModel_avg_mem_of_card_unit
-- name    : GlobalTheory.CMModel.avg_mem_of_card_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:26:03.757308+00:00
-- url     : https://prove2.me/theorems/e0a1c448-53b9-5da5-afbb-9c0c94fd1d60
-- title:
--   CMModel: avg mem of card unit
-- statement:
--   The CMModel construction uses the avg mem of card unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeierstrassCoeffsIntegralAverageChangeOfVariable.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeierstrassCoeffsIntegralAverageChangeOfVariable.lean#L13-L18

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_e0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSlopeMemStatement
import Definitions.hex_3b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassCoeffsIntegralAverageChangeOfVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped BigOperators
open GlobalTheory GlobalTheory.CMModel

theorem GlobalTheory.CMModel.avg_mem_of_card_unit (V : ValuationSubring ℂ) {ι : Type} [Fintype ι] (f : ι → ℂ)
    (hc : V.valuation (Fintype.card ι : ℂ) = 1) (hf : ∀ i, f i ∈ V) :
    (∑ i, f i) / Fintype.card ι ∈ V := by sorry
