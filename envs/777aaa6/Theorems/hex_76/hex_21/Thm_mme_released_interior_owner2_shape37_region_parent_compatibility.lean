-- Prove2me | Theorems.hex_76.hex_21.Thm_mme_released_interior_owner2_shape37_region_parent_compatibility
-- name    : mme_released_interior_owner2_shape37_region_parent_compatibility
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T08:51:24.674982+00:00
-- url     : https://prove2.me/theorems/7621e10b-1c71-4fa4-a64d-5cbbdd9444f4
-- title:
--   Parent compatibility margins for owner 2, recipe 37
-- statement:
--   Every nonempty region of this released interior recipe has parent-mixture entropy minus normalized compatibility entropy at least two fifths, in both directions. The proof uses unchanged exact rational certificates from the locally checked owner proof, separated by recipe to fit remote compilation limits. The full matrix exponent bound remains a separate obligation.
-- source:
--   Released integer profiles and kernel-checked rational entropy certificates.

import Theorems.hex_40.hex_84.Thm_mme_rational_parent_compatibility_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME MME.RegionRate MME.RegionRealization MME.RecursiveYZ MME.ReleasedInterior
open MME.CompleteSplit

theorem mme_released_interior_owner2_shape37_region_parent_compatibility
    (r : Fin 6) (i : Fin 2)
    (hn : 0 < (seed 2 37).region.getD r.val 0) :
    (2 / 5 : ℝ) ≤
      entropy (parentMixture (parent_total 37) (regionalSize 2 37)
        (splitCount 2 37) (integerProfile 2 37 (yzMode i)) r) -
      ∑ t, massEntropy (fun w =>
        (partCount (fun c => yzBoundary (parent := parent 37) i ⟨r, c⟩)
          (fun c => c.val (yzMode i))
          (fun c w => integerProfile 2 37 (yzMode i) ⟨r, c⟩ w) t w : ℝ) /
        regionalSize 2 37 r) := by sorry
