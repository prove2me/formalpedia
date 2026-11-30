-- Prove2me | Theorems.hex_fe.hex_30.Thm_LateralTheory_CohomologicalPurity_Thom_LeafRepPt_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafRepPt_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:54.717568+00:00
-- url     : https://prove2.me/theorems/fe3017dd-a624-5fae-b44f-0503b66252f5
-- title:
--   Thom: Leaf Rep Pt of
-- statement:
--   The Thom construction uses the Leaf Rep Pt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRepPtPf.lean#L162-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRepPtPf.lean#L162-L190

import Definitions.hex_db.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRep0OfVec
import Definitions.hex_88.hex_76.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRepPtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open RepPt

theorem LateralTheory.CohomologicalPurity.Thom.LeafRepPt_of : LeafRepPt := by sorry
