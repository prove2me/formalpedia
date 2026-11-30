-- Prove2me | Theorems.hex_e6.hex_16.Thm_P2M_LateralTheory_CohomologicalPurity_TubeCut_spMap_comp__30e37e3d423f
-- name    : P2M_LateralTheory_CohomologicalPurity_TubeCut_spMap_comp__30e37e3d423f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:38:09.404168+00:00
-- url     : https://prove2.me/theorems/e6163c0e-f0d4-5718-bd89-5fc75684d4f0
-- title:
--   P2 M Lateral Theory Cohomological Purity Tube Cut sp Map comp  30e37e3d423f: P2 M Lateral Theory Cohomological Purity Tube Cut sp Map comp  30e37e3d423f
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Tube Cut sp Map comp  30e37e3d423f construction uses the P2 M Lateral Theory Cohomological Purity Tube Cut sp Map comp  30e37e3d423f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdAffPf.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdAffPf.lean#L23-L26

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1d.hex_34.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem P2M_LateralTheory_CohomologicalPurity_TubeCut_spMap_comp__30e37e3d423f {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B) (g : B →+* D) :
    spMap (g.comp f) = spMap g ≫ spMap f := by sorry

alias «LateralTheory».«CohomologicalPurity».«TubeCut».«spMap_comp'» := P2M_LateralTheory_CohomologicalPurity_TubeCut_spMap_comp__30e37e3d423f
