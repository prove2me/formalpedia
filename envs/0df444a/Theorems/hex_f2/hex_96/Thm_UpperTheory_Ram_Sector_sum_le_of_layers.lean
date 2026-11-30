-- Prove2me | Theorems.hex_f2.hex_96.Thm_UpperTheory_Ram_Sector_sum_le_of_layers
-- name    : UpperTheory.Ram.Sector.sum_le_of_layers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:36.07287+00:00
-- url     : https://prove2.me/theorems/f2968c3f-3229-53a8-bd32-0a6bac103028
-- title:
--   Sector: sum le of layers
-- statement:
--   The Sector construction uses the sum le of layers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/Sector.lean#L102-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/Sector.lean#L102-L112

import Mathlib
import Definitions.hex_30.hex_14.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_Sector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
open UpperTheory UpperTheory.Ram UpperTheory.Ram.Sector
open MeasureTheory

theorem UpperTheory.Ram.Sector.sum_le_of_layers {X J : Type*} [MeasurableSpace X] (μ : Measure X) (T : J → Set X) (s : X → ℕ) (w : ℕ)
    (hw : ∀ x, s x < w) (J0 : Finset J) (M : ENNReal)
    (h : ∀ k, ∑ j ∈ J0, μ (T j ∩ {x | s x = k}) ≤ M) : ∑ j ∈ J0, μ (T j) ≤ w * M := by sorry
