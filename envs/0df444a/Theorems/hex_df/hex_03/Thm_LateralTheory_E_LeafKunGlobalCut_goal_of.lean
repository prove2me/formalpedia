-- Prove2me | Theorems.hex_df.hex_03.Thm_LateralTheory_E_LeafKunGlobalCut_goal_of
-- name    : LateralTheory.E.LeafKunGlobalCut.goal_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:49:24.505381+00:00
-- url     : https://prove2.me/theorems/df036b6c-fa92-568c-8a14-affd37ab98d2
-- title:
--   Leaf Kun Global Cut: goal of
-- statement:
--   The Leaf Kun Global Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKunGlobalCut.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKunGlobalCut.lean#L28-L30

import Definitions.hex_bb.hex_4e.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunnethCut
import Definitions.hex_0f.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunGlobalCut
import Theorems.hex_09.hex_42.Thm_LateralTheory_E_E8_goal_of
import Theorems.hex_b2.hex_0b.Thm_LateralTheory_E_LeafKunnethCut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.LeafKunnethCut
open LateralTheory LateralTheory.E LateralTheory.E.LeafKunGlobalCut

theorem LateralTheory.E.LeafKunGlobalCut.goal_of (h1 : LeafKunFT) (h2 : LeafKunAffine) (h3 : LeafKunQcqs) : LateralTheory.E.LeafKunnethCut.LeafKunGlobal := by sorry
