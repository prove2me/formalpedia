-- Prove2me | Theorems.hex_e6.hex_2d.Thm_SYK_CLT_Setting_varianceY_pi_decomposition
-- name    : SYK.CLT.Setting.varianceY_pi_decomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:54.820492+00:00
-- url     : https://prove2.me/theorems/e62dc35e-1a0f-5ed1-b804-cfcb95ebfec3
-- title:
--   Setting: variance Y pi decomposition
-- statement:
--   Exact finite-size variance split into the quadratic chaos and the
--   higher-degree remainder.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticGaussianVariance.lean#L106-L135
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticGaussianVariance.lean#L106-L135

module
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
public import Definitions.hex_9f.hex_b9.Def_SYK_CLT_Limit_QuadraticGaussianVariance
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.varianceY_pi_decomposition {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    variance (fun g : InteractionIndex (S.N n) q → ℝ =>
      S.Y β n (WithLp.toLp 2 g))
      (gaussianCouplings (InteractionIndex (S.N n) q)) =
      (β * deriv (fun b => Real.log (S.meanZ b n)) β /
        Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ))) ^ 2 +
      ‖S.higherChaosRemainderLp β n‖ ^ 2 := by sorry
