-- Prove2me | Theorems.hex_f9.hex_17.Thm_LateralTheory_CohomologicalPurity_TubeCut_indNbhd_of_nbhd
-- name    : LateralTheory.CohomologicalPurity.TubeCut.indNbhd_of_nbhd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:49:20.54428+00:00
-- url     : https://prove2.me/theorems/f917e331-89d5-50e2-b985-a26081249c81
-- title:
--   Tube Cut: ind Nbhd of nbhd
-- statement:
--   The Tube Cut construction uses the ind Nbhd of nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdAffPfNbhd.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdAffPfNbhd.lean#L8-L12

import Definitions.hex_55.hex_95.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPfQuot
import Definitions.hex_d0.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPfNbhd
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

theorem LateralTheory.CohomologicalPurity.TubeCut.indNbhd_of_nbhd {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I : Ideal A) (h : Nbhd φ I) :
    IndNbhd φ I := by sorry
