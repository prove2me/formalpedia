-- Prove2me | Theorems.hex_ec.hex_7c.Thm_GlobalTheory_LocM_Cht_CompletedClosure_isDiscreteValuationRing_intO
-- name    : GlobalTheory.LocM.Cht.CompletedClosure.isDiscreteValuationRing_intO
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T14:03:46.385318+00:00
-- url     : https://prove2.me/theorems/ec7c9ab9-4538-5454-a9d3-5b48617665da
-- title:
--   Completed Closure: is Discrete Valuation Ring int O
-- statement:
--   The Completed Closure construction uses the is Discrete Valuation Ring int O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDiscreteValuationRingIntO.lean#L10-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDiscreteValuationRingIntO.lean#L10-L62

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_e6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEmbeddingCompleteAlgClosedFixedCarrier
import Definitions.hex_63.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingIntO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Cardinal
open Formalism.MainNotions.DIV.Cons (SCF intO BigT)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.CompletedClosure

theorem GlobalTheory.LocM.Cht.CompletedClosure.isDiscreteValuationRing_intO {K : Type} [NormedField K] [IsUltrametricDist K] (π : K) (h0 : π ≠ 0)
    (h1 : ‖π‖ < 1) (h : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n) : IsDiscreteValuationRing ↥(intO K) := by sorry
