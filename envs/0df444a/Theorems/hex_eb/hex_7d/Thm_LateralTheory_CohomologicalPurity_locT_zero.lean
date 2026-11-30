-- Prove2me | Theorems.hex_eb.hex_7d.Thm_LateralTheory_CohomologicalPurity_locT_zero
-- name    : LateralTheory.CohomologicalPurity.locT_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:42:59.649864+00:00
-- url     : https://prove2.me/theorems/eb7d0b29-ede8-518f-931d-f4925aa3a8bb
-- title:
--   Cohomological Purity: loc T zero
-- statement:
--   The Cohomological Purity construction uses the loc T zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L111-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L111-L126

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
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
open LateralTheory LateralTheory.CohomologicalPurity
variable {A B : Type} [CommRing A] [CommRing B] (f : A) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (φ : A →+* B) (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
  (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ)

theorem LateralTheory.CohomologicalPurity.locT_zero [IsFiltered J] (hc : IsColimit (Cocone.mk _ t)) (j : J)
    (c : Localization.Away ((s.app j).hom f)) (hc0 : (locT f D s φ t he).app j c = 0) :
    ∃ (k : J) (g : j ⟶ k), (locD f D s).map g c = 0 := by sorry
