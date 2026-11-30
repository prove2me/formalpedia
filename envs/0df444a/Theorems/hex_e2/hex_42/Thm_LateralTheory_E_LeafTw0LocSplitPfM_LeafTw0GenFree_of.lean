-- Prove2me | Theorems.hex_e2.hex_42.Thm_LateralTheory_E_LeafTw0LocSplitPfM_LeafTw0GenFree_of
-- name    : LateralTheory.E.LeafTw0LocSplitPfM.LeafTw0GenFree_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:01:16.745103+00:00
-- url     : https://prove2.me/theorems/e242cee7-c8b4-511b-a1d4-90e520eb59c0
-- title:
--   Leaf Tw0 Loc Split Pf M: Leaf Tw0 Gen Free of
-- statement:
--   The Leaf Tw0 Loc Split Pf M construction uses the Leaf Tw0 Gen Free of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0GenFreeOf.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0GenFreeOf.lean#L25-L37

import Definitions.hex_d8.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocSplitOf
import Definitions.hex_06.hex_c7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0GenFreeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocSplitPfM

theorem LateralTheory.E.LeafTw0LocSplitPfM.LeafTw0GenFree_of (h : LeafTw0TwFree) : LateralTheory.E.LeafTw0LocSplitPf.LeafTw0GenFree := by sorry
