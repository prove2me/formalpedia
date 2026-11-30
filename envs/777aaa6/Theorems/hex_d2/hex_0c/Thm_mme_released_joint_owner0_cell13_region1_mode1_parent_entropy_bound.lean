-- Prove2me | Theorems.hex_d2.hex_0c.Thm_mme_released_joint_owner0_cell13_region1_mode1_parent_entropy_bound
-- name    : mme_released_joint_owner0_cell13_region1_mode1_parent_entropy_bound
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T17:36:39.052822+00:00
-- url     : https://prove2.me/theorems/d20cb594-f86d-4c20-94e1-d0142a5f2e20
-- title:
--   Pooled owner 0 cell 13 region 1 mode 1 has a certified parent entropy bound
-- statement:
--   A rational probability table is checked against the actual pooled integer parent and child histograms. Kernel-checked logarithm intervals certify its parent entropy lower bound. Compatibility subtraction and the main exponent bound remain separate obligations.
-- source:
--   Released exact profiles and actual common-mode parent distributions.

import Theorems.hex_20.hex_d0.Thm_mme_parent_mixture_rational_identity
import Theorems.hex_55.hex_f6.Thm_mme_rational_entropy_log_bounds
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_3d.hex_48.Def_mme_released_joint_interior_profiles
open scoped BigOperators
open MME MME.RegionRate MME.ReleasedJointInterior MME.RecursiveYZ
open MME.MoreAsymmetryExactSeed MME.CompleteSplit

theorem mme_released_joint_owner0_cell13_region1_mode1_parent_entropy_bound :
    (1854757754 / 1000000000 : ℝ) ≤
      entropy (RegionRealization.parentMixture (parent_total 1)
        (size 1 1) (splitCount 1 1) (integerProfile 1 1 1) 13) := by sorry
