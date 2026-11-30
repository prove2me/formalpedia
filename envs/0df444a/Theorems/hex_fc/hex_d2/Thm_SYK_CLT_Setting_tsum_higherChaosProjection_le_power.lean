-- Prove2me | Theorems.hex_fc.hex_d2.Thm_SYK_CLT_Setting_tsum_higherChaosProjection_le_power
-- name    : SYK.CLT.Setting.tsum_higherChaosProjection_le_power
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:33:09.639332+00:00
-- url     : https://prove2.me/theorems/fcd29ac2-d673-5b1f-8ff6-174d0e75a080
-- title:
--   Setting: tsum higher Chaos Projection le power
-- statement:
--   Uniform high-temperature bound for the sum of all Hermite degrees at least three.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosProjection.lean#L240-L284
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosProjection.lean#L240-L284

module
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
public import Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.tsum_higherChaosProjection_le_power {q : ℕ} (S : Setting q) :
    ∃ βq : ℝ, 0 < βq ∧ ∃ C : ℝ,
      ∀ β : ℝ, |β| < βq → ∀ n : ℕ,
      (∑' k : ℕ,
        ‖hermiteDegreeProjection (k + 3) (S.YGaussianLp β n)‖ ^ 2) ≤
        C * (S.N n : ℝ) ^ (-3 * ((q : ℝ) / 2 - 1)) := by sorry
