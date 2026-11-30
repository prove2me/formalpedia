-- Prove2me | Theorems.hex_ee.hex_a6.Thm_LateralTheory_CohomologicalPurity_Cl_off_map
-- name    : LateralTheory.CohomologicalPurity.Cl.off_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:39.772538+00:00
-- url     : https://prove2.me/theorems/eea64100-acbe-567a-8440-2f0c2972a853
-- title:
--   Cl: off map
-- statement:
--   The Cl construction uses the off map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafClCut.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafClCut.lean#L122-L126

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
attribute [instance] Frame.cr

theorem LateralTheory.CohomologicalPurity.Cl.off_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I : Ideal A) :
    off B (I.map φ) = Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ off A I := by sorry
