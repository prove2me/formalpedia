-- Prove2me | Theorems.hex_e7.hex_12.Thm_GlobalTheory_valuationRing_rootOfUnity_lift_reduce
-- name    : GlobalTheory.valuationRing_rootOfUnity_lift_reduce
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:45:53.343043+00:00
-- url     : https://prove2.me/theorems/e712bf05-cf87-4c5c-b4ee-98e5169cdf52
-- title:
--   Global Theory: valuation Ring root Of Unity lift reduce
-- statement:
--   The Global Theory construction uses the valuation Ring root Of Unity lift reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationRingRootOfUnityLiftReduce.lean#L21-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationRingRootOfUnityLiftReduce.lean#L21-L54

import Mathlib
import Definitions.hex_66.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingRootOfUnityLiftReduce
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.valuationRing_rootOfUnity_lift_reduce : ∀ (U Ω k : Type) [CommRing U] [IsDomain U] [ValuationRing U] [Field Ω]
    [Algebra U Ω] [IsFractionRing U Ω] [Field k] (h : U →+* k) (n : ℕ), IsUnit (n : U) → ∀ ζ : Ωˣ, ζ ^ n = 1 →
    ∃! z : Uˣ, algebraMap U Ω z = ζ ∧ (IsPrimitiveRoot ζ n → IsPrimitiveRoot (Units.map (h : U →* k) z) n) := by sorry
