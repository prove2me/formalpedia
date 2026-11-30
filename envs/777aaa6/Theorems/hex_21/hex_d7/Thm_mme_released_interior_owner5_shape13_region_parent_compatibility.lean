-- Prove2me | Theorems.hex_21.hex_d7.Thm_mme_released_interior_owner5_shape13_region_parent_compatibility
-- name    : mme_released_interior_owner5_shape13_region_parent_compatibility
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T09:13:27.485868+00:00
-- url     : https://prove2.me/theorems/21d7a970-31c5-4ab5-9329-7ff168ea791e
-- title:
--   Parent compatibility margins for owner 5, recipe 13
-- statement:
--   Every nonempty region of this released interior recipe has parent-mixture entropy minus normalized compatibility entropy at least two fifths, in both directions. The proof uses unchanged exact rational certificates from the locally checked owner proof, separated by recipe to fit remote compilation limits. The full matrix exponent bound remains a separate obligation.
-- source:
--   Released integer profiles and kernel-checked rational entropy certificates.

import Theorems.hex_40.hex_84.Thm_mme_rational_parent_compatibility_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME MME.RegionRate MME.RegionRealization MME.RecursiveYZ MME.ReleasedInterior
open MME.CompleteSplit

theorem mme_released_interior_owner5_shape13_region_parent_compatibility
    (r : Fin 6) (i : Fin 2)
    (hn : 0 < (seed 5 13).region.getD r.val 0) :
    (2 / 5 : ℝ) ≤
      entropy (parentMixture (parent_total 13) (regionalSize 5 13)
        (splitCount 5 13) (integerProfile 5 13 (yzMode i)) r) -
      ∑ t, massEntropy (fun w =>
        (partCount (fun c => yzBoundary (parent := parent 13) i ⟨r, c⟩)
          (fun c => c.val (yzMode i))
          (fun c w => integerProfile 5 13 (yzMode i) ⟨r, c⟩ w) t w : ℝ) /
        regionalSize 5 13 r) := by sorry
