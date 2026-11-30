-- Prove2me | Theorems.hex_fc.hex_cb.Thm_LateralTheory_E_LeafLocalExtendPf_LeafLocalExtend_of
-- name    : LateralTheory.E.LeafLocalExtendPf.LeafLocalExtend_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:20.731877+00:00
-- url     : https://prove2.me/theorems/fccbba53-117c-531c-ac9a-f0bbdcc3f292
-- title:
--   Leaf Local Extend Pf: Leaf Local Extend of
-- statement:
--   The Leaf Local Extend Pf construction uses the Leaf Local Extend of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLocalExtendPf.lean#L22-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLocalExtendPf.lean#L22-L39

import Definitions.hex_87.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtendCut
import Definitions.hex_1f.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocalExtendPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafLocalExtendPf

theorem LateralTheory.E.LeafLocalExtendPf.LeafLocalExtend_of : LateralTheory.E.LeafExtendCut.LeafLocalExtend := by sorry
