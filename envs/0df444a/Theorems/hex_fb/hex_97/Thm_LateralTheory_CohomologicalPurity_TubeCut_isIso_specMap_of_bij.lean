-- Prove2me | Theorems.hex_fb.hex_97.Thm_LateralTheory_CohomologicalPurity_TubeCut_isIso_specMap_of_bij
-- name    : LateralTheory.CohomologicalPurity.TubeCut.isIso_specMap_of_bij
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:38:21.500124+00:00
-- url     : https://prove2.me/theorems/fb972890-d89b-5621-a5d1-22b752c5f935
-- title:
--   Tube Cut: is Iso spec Map of bij
-- statement:
--   The Tube Cut construction uses the is Iso spec Map of bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocIsoPf.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocIsoPf.lean#L22-L25

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_e1.hex_b8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocIsoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.isIso_specMap_of_bij {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hb : Function.Bijective f) :
    IsIso (Spec.map (CommRingCat.ofHom f)) := by sorry
