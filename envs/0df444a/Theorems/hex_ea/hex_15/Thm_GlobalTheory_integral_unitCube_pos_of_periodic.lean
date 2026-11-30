-- Prove2me | Theorems.hex_ea.hex_15.Thm_GlobalTheory_integral_unitCube_pos_of_periodic
-- name    : GlobalTheory.integral_unitCube_pos_of_periodic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:28:40.871825+00:00
-- url     : https://prove2.me/theorems/ea15de7c-36e5-47d5-b5c1-c7610c3b0dad
-- title:
--   Global Theory: integral unit Cube pos of periodic
-- statement:
--   The Global Theory construction uses the integral unit Cube pos of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicNonnegIntegralPos.lean#L7-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicNonnegIntegralPos.lean#L7-L36

import Mathlib
import Definitions.hex_1f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicNonnegIntegralPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.integral_unitCube_pos_of_periodic :
    ∀ (ι : Type) [Fintype ι] (f : (ι → ℝ) → ℝ), Continuous f → (∀ x, 0 ≤ f x) →
      (∀ (x : ι → ℝ) (n : ι → ℤ), f (x + fun i => (n i : ℝ)) = f x) → (∃ x, f x ≠ 0) →
      0 < ∫ x in Icc (0 : ι → ℝ) 1, f x := by sorry
