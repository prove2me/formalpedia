-- Prove2me | Theorems.hex_e2.hex_3f.Thm_GlobalTheory_SchwartzFormIntegral_norm_embLin_le
-- name    : GlobalTheory.SchwartzFormIntegral.norm_embLin_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:04:36.979823+00:00
-- url     : https://prove2.me/theorems/e23f7ae1-f8b1-4f27-a7f6-4e02a6153fa3
-- title:
--   Schwartz Form Integral: norm emb Lin le
-- statement:
--   The Schwartz Form Integral construction uses the norm emb Lin le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralEqOfBounds.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralEqOfBounds.lean#L53-L62

import Mathlib
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwartzFormIntegral
open scoped BoundedContinuousFunction
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem GlobalTheory.SchwartzFormIntegral.norm_embLin_le (N : ℕ) (φ : SchwartzMap D ℂ) :
    ‖embLin N φ‖ ≤ ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
      SchwartzMap.seminorm ℂ m n φ := by sorry
