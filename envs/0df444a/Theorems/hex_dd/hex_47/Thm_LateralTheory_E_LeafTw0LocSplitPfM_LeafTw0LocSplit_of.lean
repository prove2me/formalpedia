-- Prove2me | Theorems.hex_dd.hex_47.Thm_LateralTheory_E_LeafTw0LocSplitPfM_LeafTw0LocSplit_of
-- name    : LateralTheory.E.LeafTw0LocSplitPfM.LeafTw0LocSplit_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:08:41.453596+00:00
-- url     : https://prove2.me/theorems/dd475b01-dfea-4fbd-8781-b6741da54ae4
-- title:
--   Leaf Tw0 Loc Split Pf M: Leaf Tw0 Loc Split of
-- statement:
--   The Leaf Tw0 Loc Split Pf M construction uses the Leaf Tw0 Loc Split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0GenFreeOf.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0GenFreeOf.lean#L39-L41

import Definitions.hex_d8.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocSplitOf
import Definitions.hex_06.hex_c7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0GenFreeOf
import Theorems.hex_06.hex_d5.Thm_LateralTheory_E_LeafTw0LocSplitPf_LeafTw0LocSplit_of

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

theorem LateralTheory.E.LeafTw0LocSplitPfM.LeafTw0LocSplit_of (h1 : LateralTheory.E.LeafTw0LocSplitPf.LeafTw0LocGen) (h2 : LeafTw0TwFree) :
    LateralTheory.E.LeafTensMonoPf.LeafTw0LocSplit := by sorry
