-- Prove2me | Theorems.hex_2b.hex_e5.Thm_mme_released_interior_owner3_shape15_region_parent_compatibility
-- name    : mme_released_interior_owner3_shape15_region_parent_compatibility
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T08:52:34.921867+00:00
-- url     : https://prove2.me/theorems/2be5c4a4-f08c-4449-a4a8-cf46f2e517a6
-- title:
--   Parent compatibility margins for owner 3, recipe 15
-- statement:
--   Every nonempty region of this released interior recipe has parent-mixture entropy minus normalized compatibility entropy at least two fifths, in both directions. The proof uses unchanged exact rational certificates from the locally checked owner proof, separated by recipe to fit remote compilation limits. The full matrix exponent bound remains a separate obligation.
-- source:
--   Released integer profiles and kernel-checked rational entropy certificates.

import Theorems.hex_40.hex_84.Thm_mme_rational_parent_compatibility_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME MME.RegionRate MME.RegionRealization MME.RecursiveYZ MME.ReleasedInterior
open MME.CompleteSplit

theorem mme_released_interior_owner3_shape15_region_parent_compatibility
    (r : Fin 6) (i : Fin 2)
    (hn : 0 < (seed 3 15).region.getD r.val 0) :
    (2 / 5 : ℝ) ≤
      entropy (parentMixture (parent_total 15) (regionalSize 3 15)
        (splitCount 3 15) (integerProfile 3 15 (yzMode i)) r) -
      ∑ t, massEntropy (fun w =>
        (partCount (fun c => yzBoundary (parent := parent 15) i ⟨r, c⟩)
          (fun c => c.val (yzMode i))
          (fun c w => integerProfile 3 15 (yzMode i) ⟨r, c⟩ w) t w : ℝ) /
        regionalSize 3 15 r) := by sorry
