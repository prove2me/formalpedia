-- Prove2me | Theorems.hex_ef.hex_7c.Thm_SYK_CLT_Setting_scaled_varianceZ_over_mean_sq_tendsto
-- name    : SYK.CLT.Setting.scaled_varianceZ_over_mean_sq_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:58.079415+00:00
-- url     : https://prove2.me/theorems/ef7cd761-1353-59db-9b4a-4fca1af0c41e
-- title:
--   Setting: scaled variance Z over mean sq tendsto
-- statement:
--   Exact normalization of the partition-function variance has the predicted
--   limit, including at zero inverse temperature.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticGaussianVariance.lean#L190-L207
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticGaussianVariance.lean#L190-L207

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

theorem SYK.CLT.Setting.scaled_varianceZ_over_mean_sq_tendsto {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      Tendsto (fun n => S.fluctuationScale n ^ 2 * S.varianceZ β n /
        S.meanZ β n ^ 2) atTop
        (𝓝 (limitVariance q hFE.ℓ β : ℝ)) := by sorry
