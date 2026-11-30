-- Prove2me | Theorems.hex_f7.hex_fb.Thm_LateralTheory_CohomologicalPurity_TubeCut_PbSumPf_types_univ
-- name    : LateralTheory.CohomologicalPurity.TubeCut.PbSumPf.types_univ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:42:41.607764+00:00
-- url     : https://prove2.me/theorems/f7fb18ed-be40-5e3a-a4bb-cd1feef71e26
-- title:
--   Pb Sum Pf: types univ
-- statement:
--   The Pb Sum Pf construction uses the types univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPbSumPfR.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPbSumPfR.lean#L8-L36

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

theorem LateralTheory.CohomologicalPurity.TubeCut.PbSumPf.types_univ {A : Type} {F : Discrete A ⥤ Type} (c : Cocone F) (hc : IsColimit c) :
    IsUniversalColimit c := by sorry
