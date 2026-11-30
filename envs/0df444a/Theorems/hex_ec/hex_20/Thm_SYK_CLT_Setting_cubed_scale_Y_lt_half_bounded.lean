-- Prove2me | Theorems.hex_ec.hex_20.Thm_SYK_CLT_Setting_cubed_scale_Y_lt_half_bounded
-- name    : SYK.CLT.Setting.cubed_scale_Y_lt_half_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:23.577377+00:00
-- url     : https://prove2.me/theorems/ec2093cc-c86d-54a9-9cf8-e1d280183c9d
-- title:
--   Setting: cubed scale Y lt half bounded
-- statement:
--   The bad event in the proof of `thm:free-energy-clt` has probability
--   `O(N^(-3a))`, where `a = q/2 - 1`. The bound uses fourth moments of the
--   second chaos and the quantitative higher-chaos remainder bound.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Asymptotics.lean#L283-L348
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Asymptotics.lean#L283-L348

module
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_9f.hex_b9.Def_SYK_CLT_Limit_QuadraticGaussianVariance
public import Definitions.hex_9a.hex_75.Def_SYK_CLT_Log_EventBound
public import Definitions.hex_14.hex_82.Def_SYK_Probability_LpDistributionTransfer
public import Definitions.hex_d6.hex_c4.Def_SYK_CLT_Log_Asymptotics
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos SYK.Probability
open SYK SYK.CLT

theorem SYK.CLT.Setting.cubed_scale_Y_lt_half_bounded {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        S.fluctuationScale n ^ 3 *
          (standardGaussianMeasure (S.N n) q).real
            {g | S.Y β n g < (1 / 2 : ℝ)} ≤ C := by sorry
