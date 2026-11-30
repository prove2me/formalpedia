-- Prove2me | Theorems.hex_f2.hex_03.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_off_le
-- name    : LateralTheory.CohomologicalPurity.TubeCut.prd_off_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:25.609751+00:00
-- url     : https://prove2.me/theorems/f203080e-c6a6-59b0-b6c5-afd6e84310db
-- title:
--   Tube Cut: prd off le
-- statement:
--   The Tube Cut construction uses the prd off le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L77-L83

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.prd_off_le {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A) (J : Ideal B)
    (hJ : J ≤ I.map f) : off B J ≤ Spec.map (CommRingCat.ofHom f) ⁻¹ᵁ off A I := by sorry
