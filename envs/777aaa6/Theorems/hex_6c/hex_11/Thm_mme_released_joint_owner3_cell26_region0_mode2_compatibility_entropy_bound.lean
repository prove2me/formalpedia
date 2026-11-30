-- Prove2me | Theorems.hex_6c.hex_11.Thm_mme_released_joint_owner3_cell26_region0_mode2_compatibility_entropy_bound
-- name    : mme_released_joint_owner3_cell26_region0_mode2_compatibility_entropy_bound
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T14:31:15.543501+00:00
-- url     : https://prove2.me/theorems/6c11b592-3b08-471c-9a40-73d477d632a2
-- title:
--   Pooled owner 3 cell 26 region 0 mode 2 has a certified compatibility entropy bound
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

theorem mme_released_joint_owner3_cell26_region0_mode2_compatibility_entropy_bound :
    ((∑ c : MME.RecursiveThinSplit.Split 4 (parent 0 161),
        if yzBoundary 1 ⟨161, c⟩ then massEntropy (fun w ↦ ((integerProfile 0 1 2) ⟨161, c⟩ w : ℝ)) else 0) +
      ∑ a : Fin 5, massEntropy (fun w ↦ ∑ c : MME.RecursiveThinSplit.Split 4 (parent 0 161),
        if ¬ yzBoundary 1 ⟨161, c⟩ ∧ c.val 2 = a then ((integerProfile 0 1 2) ⟨161, c⟩ w : ℝ) else 0)) ≤
      (denominator : ℝ) ^ 5 * (26547139278 / 1000000000000 : ℝ) := by sorry
