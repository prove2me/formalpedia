-- Prove2me | Theorems.hex_e1.hex_3b.Thm_GlobalTheory_prod_interval_mirror_split
-- name    : GlobalTheory.prod_interval_mirror_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:42:54.725031+00:00
-- url     : https://prove2.me/theorems/e13b3f47-869d-4a3f-920e-67fd5f7cd8e6
-- title:
--   Global Theory: prod interval mirror split
-- statement:
--   The Global Theory construction uses the prod interval mirror split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdFirstBlocksByLayers.lean#L7-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdFirstBlocksByLayers.lean#L7-L42

import Mathlib
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdFirstBlocksByLayers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory

theorem GlobalTheory.prod_interval_mirror_split (a i : ℕ) (hi : i < a) (f : ℕ → ℝ) :
    ∏ p ∈ (Finset.range (2 * a + 1)).filter (fun p => i < p ∧ i + p ≤ 2 * a), f p
      = (∏ k ∈ Finset.Ioo i a, f k * f (2 * a - k)) * (f a * f (2 * a - i)) := by sorry
