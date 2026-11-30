-- Prove2me | Theorems.hex_f7.hex_ae.Thm_LateralTheory_CohomologicalPurity_TubeCut_PbSumPf_pb_of_eq
-- name    : LateralTheory.CohomologicalPurity.TubeCut.PbSumPf.pb_of_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:42:41.047659+00:00
-- url     : https://prove2.me/theorems/f7ae24dc-dce6-51a3-b8df-41c95a0fb6f1
-- title:
--   Pb Sum Pf: pb of eq
-- statement:
--   The Pb Sum Pf construction uses the pb of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPbSumPfR.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPbSumPfR.lean#L52-L53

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

theorem LateralTheory.CohomologicalPurity.TubeCut.PbSumPf.pb_of_eq {C : Type*} [Category C] {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f f' : X ⟶ Z} {g : Y ⟶ Z}
    (e : f = f') (hp : IsPullback fst snd f' g) : IsPullback fst snd f g := by sorry
