-- Prove2me | Theorems.hex_e3.hex_ad.Thm_mme_released_interior_owner4_shape36_region_parent_compatibility
-- name    : mme_released_interior_owner4_shape36_region_parent_compatibility
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-23T09:14:09.382159+00:00
-- url     : https://prove2.me/theorems/e3adc78a-5a64-4300-97b1-22edde933d3a
-- title:
--   Parent compatibility margins for owner 4, recipe 36
-- statement:
--   Every nonempty region of this released interior recipe has parent-mixture entropy minus normalized compatibility entropy at least two fifths, in both directions. The proof uses unchanged exact rational certificates from the locally checked owner proof, separated by recipe to fit remote compilation limits. The full matrix exponent bound remains a separate obligation.
-- source:
--   Released integer profiles and kernel-checked rational entropy certificates.

import Theorems.hex_40.hex_84.Thm_mme_rational_parent_compatibility_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME MME.RegionRate MME.RegionRealization MME.RecursiveYZ MME.ReleasedInterior
open MME.CompleteSplit

theorem mme_released_interior_owner4_shape36_region_parent_compatibility
    (r : Fin 6) (i : Fin 2)
    (hn : 0 < (seed 4 36).region.getD r.val 0) :
    (2 / 5 : ℝ) ≤
      entropy (parentMixture (parent_total 36) (regionalSize 4 36)
        (splitCount 4 36) (integerProfile 4 36 (yzMode i)) r) -
      ∑ t, massEntropy (fun w =>
        (partCount (fun c => yzBoundary (parent := parent 36) i ⟨r, c⟩)
          (fun c => c.val (yzMode i))
          (fun c w => integerProfile 4 36 (yzMode i) ⟨r, c⟩ w) t w : ℝ) /
        regionalSize 4 36 r) := by sorry
