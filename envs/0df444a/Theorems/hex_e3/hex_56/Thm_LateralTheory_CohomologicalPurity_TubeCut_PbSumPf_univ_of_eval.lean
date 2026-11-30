-- Prove2me | Theorems.hex_e3.hex_56.Thm_LateralTheory_CohomologicalPurity_TubeCut_PbSumPf_univ_of_eval
-- name    : LateralTheory.CohomologicalPurity.TubeCut.PbSumPf.univ_of_eval
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:42:47.8465+00:00
-- url     : https://prove2.me/theorems/e356ca82-43dc-5ba8-bdc8-06fef666048d
-- title:
--   Pb Sum Pf: univ of eval
-- statement:
--   The Pb Sum Pf construction uses the univ of eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPbSumPfR.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPbSumPfR.lean#L38-L45

import Definitions.hex_46.hex_fc.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsSumPfR
import Definitions.hex_9a.hex_64.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPbSumPfR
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.PbSumPf

theorem LateralTheory.CohomologicalPurity.TubeCut.PbSumPf.univ_of_eval {J C D : Type*} [Category J] [Category C] [Category D] [HasPullbacks D]
    (F : J ⥤ C ⥤ D) (c : Cocone F)
    (hc : ∀ x : C, IsUniversalColimit (((evaluation C D).obj x).mapCocone c)) : IsUniversalColimit c := by sorry
