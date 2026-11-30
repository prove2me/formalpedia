-- Prove2me | Theorems.hex_e9.hex_8b.Thm_GlobalTheory_ZeroDetect_pole_small
-- name    : GlobalTheory.ZeroDetect.pole_small
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:12:05.855042+00:00
-- url     : https://prove2.me/theorems/e98b76c5-6efe-5fbd-accc-9848d07e72c9
-- title:
--   Zero Detect: pole small
-- statement:
--   The Zero Detect construction uses the pole small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ZetaZeroDetect.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ZetaZeroDetect.lean#L8-L36

import Mathlib
import Definitions.hex_a7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumTruncConv
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormRiemannZetaSubPartialSumLeStatement
import Definitions.hex_bd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaZeroDetect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ZeroDetect

theorem GlobalTheory.ZeroDetect.pole_small : ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q →
    (1 + Real.log ((Q ^ 3 : ℕ) : ℝ)) * (((Q : ℝ) ^ 6) ^ ((1 : ℝ) / 400) / (Q : ℝ) ^ ((1 : ℝ) / 20))
      ≤ 1 / 4 := by sorry
