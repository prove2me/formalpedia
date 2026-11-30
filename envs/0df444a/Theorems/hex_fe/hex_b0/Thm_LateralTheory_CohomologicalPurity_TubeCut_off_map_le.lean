-- Prove2me | Theorems.hex_fe.hex_b0.Thm_LateralTheory_CohomologicalPurity_TubeCut_off_map_le
-- name    : LateralTheory.CohomologicalPurity.TubeCut.off_map_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:54:41.807633+00:00
-- url     : https://prove2.me/theorems/feb0af81-8cb7-537b-9858-ac2998305df5
-- title:
--   Tube Cut: off map le
-- statement:
--   The Tube Cut construction uses the off map le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcAffPf.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcAffPf.lean#L8-L15

import Definitions.hex_d0.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPfNbhd
import Definitions.hex_60.hex_6f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcAffPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.off_map_le {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (J : Ideal A) :
    off B (J.map φ) ≤ Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ off A J := by sorry
