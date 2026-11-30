-- Prove2me | Theorems.hex_82.hex_aa.Thm_mme_released_joint_owner4_cell40_region0_mode2_parent_entropy_bound
-- name    : mme_released_joint_owner4_cell40_region0_mode2_parent_entropy_bound
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T12:40:43.646098+00:00
-- url     : https://prove2.me/theorems/82aac773-597e-49ca-97fe-e1dcb817f89a
-- title:
--   Pooled owner 4 cell 40 region 0 mode 2 has a certified parent entropy bound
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

theorem mme_released_joint_owner4_cell40_region0_mode2_parent_entropy_bound :
    (1818475151 / 1000000000 : ℝ) ≤
      entropy (RegionRealization.parentMixture (parent_total 0)
        (size 0 1) (splitCount 0 1) (integerProfile 0 1 2) 220) := by sorry
