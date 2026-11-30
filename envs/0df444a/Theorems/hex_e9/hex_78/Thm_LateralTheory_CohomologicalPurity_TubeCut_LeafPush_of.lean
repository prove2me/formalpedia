-- Prove2me | Theorems.hex_e9.hex_78.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafPush_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafPush_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:49.948721+00:00
-- url     : https://prove2.me/theorems/e9787aaa-2de8-5d30-99e6-3b64d075e84f
-- title:
--   Tube Cut: Leaf Push of
-- statement:
--   The Tube Cut construction uses the Leaf Push of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPushPf.lean#L51-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPushPf.lean#L51-L51

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_0b.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPushPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafPush_of : LeafPush := by sorry
