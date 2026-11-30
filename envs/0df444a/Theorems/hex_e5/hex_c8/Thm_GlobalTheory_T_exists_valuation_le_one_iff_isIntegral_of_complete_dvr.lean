-- Prove2me | Theorems.hex_e5.hex_c8.Thm_GlobalTheory_T_exists_valuation_le_one_iff_isIntegral_of_complete_dvr
-- name    : GlobalTheory.T.exists_valuation_le_one_iff_isIntegral_of_complete_dvr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:26:03.413619+00:00
-- url     : https://prove2.me/theorems/e5c8a662-924b-4c2e-b7d8-d1ce8a48fb22
-- title:
--   T: exists valuation le one iff is Integral of complete dvr
-- statement:
--   The T construction uses the exists valuation le one iff is Integral of complete dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationLeOneIffIsIntegralOfCompleteDvrStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationLeOneIffIsIntegralOfCompleteDvrStatement.lean#L5-L6

import Mathlib
import Definitions.hex_ef.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLeOneIffIsIntegralOfCompleteDvr
import Definitions.hex_3d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLeOneIffIsIntegralOfCompleteDvrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_valuation_le_one_iff_isIntegral_of_complete_dvr : ∀ (R Ω : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field Ω] [Algebra R Ω] [Algebra.IsAlgebraic R Ω], Function.Injective (algebraMap R Ω) → ∃ v : Valuation Ω ℝ≥0, ∀ x : Ω, v x ≤ 1 ↔ IsIntegral R x := by sorry
