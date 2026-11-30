-- Prove2me | Theorems.hex_e3.hex_8c.Thm_GlobalTheory_NonarchimedeanSumBound_main
-- name    : GlobalTheory.NonarchimedeanSumBound.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:05:50.860252+00:00
-- url     : https://prove2.me/theorems/e38c06a5-4046-423e-95d4-c35eb67d71d6
-- title:
--   Nonarchimedean Sum Bound: main
-- statement:
--   The Nonarchimedean Sum Bound construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLeOfNonarch.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLeOfNonarch.lean#L17-L18

import Mathlib
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLeOfNonarch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NonarchimedeanSumBound

theorem GlobalTheory.NonarchimedeanSumBound.main : ∀ {K : Type} [inst : Field K] (w : AbsoluteValue K ℝ), IsNonarchimedean (⇑w : K → ℝ) → ∀ {ι : Type} (s : Finset ι) (f : ι → K) {c : ℝ}, (0 : ℝ) ≤ c → (∀ i ∈ s, (w : K → ℝ) (f i) ≤ c) → (w : K → ℝ) (∑ i ∈ s, f i) ≤ c := by sorry
