-- Prove2me | Theorems.hex_e1.hex_f0.Thm_LateralTheory_E_H0Lifting_etale_sheaf_epi_lifts_degree_zero_derived_maps_locally
-- name    : LateralTheory.E.H0Lifting.etale_sheaf_epi_lifts_degree_zero_derived_maps_locally
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:11.200629+00:00
-- url     : https://prove2.me/theorems/e1f0d165-e6ad-539b-857f-2ae11f161d93
-- title:
--   H0 Lifting: etale sheaf epi lifts degree zero derived maps locally
-- statement:
--   The H0 Lifting construction uses the etale sheaf epi lifts degree zero derived maps locally property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0Lifting.lean#L104-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0Lifting.lean#L104-L115

import Definitions.hex_d1.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafShIsoOf
import Definitions.hex_36.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_H0Lifting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.H0Lifting
open LateralTheory.E.LeafDegCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafShIsoPf

theorem LateralTheory.E.H0Lifting.etale_sheaf_epi_lifts_degree_zero_derived_maps_locally : EtaleDerivedDegreeZeroHomologyLocallyLifts := by sorry
