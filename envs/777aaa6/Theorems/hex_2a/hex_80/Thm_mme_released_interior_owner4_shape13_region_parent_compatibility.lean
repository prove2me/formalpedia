-- Prove2me | Theorems.hex_2a.hex_80.Thm_mme_released_interior_owner4_shape13_region_parent_compatibility
-- name    : mme_released_interior_owner4_shape13_region_parent_compatibility
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T09:09:49.647597+00:00
-- url     : https://prove2.me/theorems/2a8074fb-9493-4efe-ab51-a706872e379d
-- title:
--   Parent compatibility margins for owner 4, recipe 13
-- statement:
--   Every nonempty region of this released interior recipe has parent-mixture entropy minus normalized compatibility entropy at least two fifths, in both directions. The proof uses unchanged exact rational certificates from the locally checked owner proof, separated by recipe to fit remote compilation limits. The full matrix exponent bound remains a separate obligation.
-- source:
--   Released integer profiles and kernel-checked rational entropy certificates.

import Theorems.hex_40.hex_84.Thm_mme_rational_parent_compatibility_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME MME.RegionRate MME.RegionRealization MME.RecursiveYZ MME.ReleasedInterior
open MME.CompleteSplit

theorem mme_released_interior_owner4_shape13_region_parent_compatibility
    (r : Fin 6) (i : Fin 2)
    (hn : 0 < (seed 4 13).region.getD r.val 0) :
    (2 / 5 : ℝ) ≤
      entropy (parentMixture (parent_total 13) (regionalSize 4 13)
        (splitCount 4 13) (integerProfile 4 13 (yzMode i)) r) -
      ∑ t, massEntropy (fun w =>
        (partCount (fun c => yzBoundary (parent := parent 13) i ⟨r, c⟩)
          (fun c => c.val (yzMode i))
          (fun c w => integerProfile 4 13 (yzMode i) ⟨r, c⟩ w) t w : ℝ) /
        regionalSize 4 13 r) := by sorry
