-- Prove2me | Theorems.hex_88.hex_cc.Thm_mme_released_joint_owner2_cell20_region0_mode2_compatibility_entropy_bound
-- name    : mme_released_joint_owner2_cell20_region0_mode2_compatibility_entropy_bound
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T14:27:33.857901+00:00
-- url     : https://prove2.me/theorems/88cca38b-f880-4161-bf5a-7937f3bcf0f0
-- title:
--   Pooled owner 2 cell 20 region 0 mode 2 has a certified compatibility entropy bound
-- statement:
--   A rational mass table is checked against the actual integer compatibility histograms in one parent component. Boundary cells remain separate and interior cells are pooled by the retained coordinate. Kernel-checked logarithm intervals certify an upper bound for their homogeneous entropy sum. Regional aggregation and the main exponent bound remain separate obligations.
-- source:
--   Released exact profiles and actual parent-component compatibility classes.

import Theorems.hex_a9.hex_30.Thm_mme_rational_scaled_mass_entropy_sum_upper_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_3d.hex_48.Def_mme_released_joint_interior_profiles
import Definitions.hex_38.hex_a5.Def_mme_regional_split_entropy_data
open scoped BigOperators Classical
open MME MME.RegionRate MME.ReleasedJointInterior MME.RecursiveYZ
open MME.MoreAsymmetryExactSeed MME.CompleteSplit

theorem mme_released_joint_owner2_cell20_region0_mode2_compatibility_entropy_bound :
    ((∑ c : MME.RecursiveThinSplit.Split 4 (parent 0 110),
        if yzBoundary 1 ⟨110, c⟩ then massEntropy (fun w ↦ ((integerProfile 0 1 2) ⟨110, c⟩ w : ℝ)) else 0) +
      ∑ a : Fin 5, massEntropy (fun w ↦ ∑ c : MME.RecursiveThinSplit.Split 4 (parent 0 110),
        if ¬ yzBoundary 1 ⟨110, c⟩ ∧ c.val 2 = a then ((integerProfile 0 1 2) ⟨110, c⟩ w : ℝ) else 0)) ≤
      (denominator : ℝ) ^ 5 * (27441019115 / 1000000000000 : ℝ) := by sorry
