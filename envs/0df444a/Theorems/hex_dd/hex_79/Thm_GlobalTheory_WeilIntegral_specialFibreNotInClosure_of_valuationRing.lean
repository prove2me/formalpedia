-- Prove2me | Theorems.hex_dd.hex_79.Thm_GlobalTheory_WeilIntegral_specialFibreNotInClosure_of_valuationRing
-- name    : GlobalTheory.WeilIntegral.specialFibreNotInClosure_of_valuationRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:52:45.975826+00:00
-- url     : https://prove2.me/theorems/dd79248d-5b9b-561f-af0e-d7da28691a62
-- title:
--   Weil Integral: special Fibre Not In Closure of valuation Ring
-- statement:
--   The Weil Integral construction uses the special Fibre Not In Closure of valuation Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialFibreNotInClosureOfValuationRing.lean#L108-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialFibreNotInClosureOfValuationRing.lean#L108-L142

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_e0.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosureOfValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilIntegral

theorem GlobalTheory.WeilIntegral.specialFibreNotInClosure_of_valuationRing (p : ℕ) (O : Type) [CommRing O] [IsDomain O]
    [ValuationRing O] : SpecialFibreNotInClosure p O := by sorry
