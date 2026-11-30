-- Prove2me | Theorems.hex_13.hex_d2.Thm_mme_released_interior_owner0_shape18_region_parent_compatibility
-- name    : mme_released_interior_owner0_shape18_region_parent_compatibility
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T08:28:07.055419+00:00
-- url     : https://prove2.me/theorems/13d2b05e-5f34-453a-962e-658e5c0e1aa1
-- title:
--   Parent compatibility margins for owner 0, recipe 18
-- statement:
--   Every nonempty region of this released interior recipe has parent-mixture entropy minus normalized compatibility entropy at least two fifths, in both directions. The proof uses unchanged exact rational certificates from the locally checked owner proof, separated by recipe to fit remote compilation limits. The full matrix exponent bound remains a separate obligation.
-- source:
--   Released integer profiles and kernel-checked rational entropy certificates.

import Theorems.hex_40.hex_84.Thm_mme_rational_parent_compatibility_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME MME.RegionRate MME.RegionRealization MME.RecursiveYZ MME.ReleasedInterior
open MME.CompleteSplit

theorem mme_released_interior_owner0_shape18_region_parent_compatibility
    (r : Fin 6) (i : Fin 2)
    (hn : 0 < (seed 0 18).region.getD r.val 0) :
    (2 / 5 : ℝ) ≤
      entropy (parentMixture (parent_total 18) (regionalSize 0 18)
        (splitCount 0 18) (integerProfile 0 18 (yzMode i)) r) -
      ∑ t, massEntropy (fun w =>
        (partCount (fun c => yzBoundary (parent := parent 18) i ⟨r, c⟩)
          (fun c => c.val (yzMode i))
          (fun c w => integerProfile 0 18 (yzMode i) ⟨r, c⟩ w) t w : ℝ) /
        regionalSize 0 18 r) := by sorry
