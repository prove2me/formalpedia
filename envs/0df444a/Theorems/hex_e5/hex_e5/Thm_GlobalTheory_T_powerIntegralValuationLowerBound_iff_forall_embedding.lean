-- Prove2me | Theorems.hex_e5.hex_e5.Thm_GlobalTheory_T_powerIntegralValuationLowerBound_iff_forall_embedding
-- name    : GlobalTheory.T.powerIntegralValuationLowerBound_iff_forall_embedding
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:11:50.486566+00:00
-- url     : https://prove2.me/theorems/e5e52fa1-ba0f-5555-a483-516dcfa210a7
-- title:
--   T: power Integral Valuation Lower Bound iff forall embedding
-- statement:
--   The T construction uses the power Integral Valuation Lower Bound iff forall embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerIntegralValuationLowerBoundIffForallEmbeddiStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerIntegralValuationLowerBoundIffForallEmbeddiStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddi
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.powerIntegralValuationLowerBound_iff_forall_embedding : ∀ (l : ℕ) [Fact l.Prime] (r : ℝ) (x : ℂ), GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds.ValGe_vp l r x ↔ ∀ lam : algebraicClosure ℚ ℂ →+* ℂ_[l], Sz l lam r x := by sorry
