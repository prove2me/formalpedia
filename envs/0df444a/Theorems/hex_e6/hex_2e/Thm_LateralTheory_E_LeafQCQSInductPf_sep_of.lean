-- Prove2me | Theorems.hex_e6.hex_2e.Thm_LateralTheory_E_LeafQCQSInductPf_sep_of
-- name    : LateralTheory.E.LeafQCQSInductPf.sep_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:05:12.933136+00:00
-- url     : https://prove2.me/theorems/e62ed282-b2cd-5725-90bd-f696600866e5
-- title:
--   Leaf QCQSInduct Pf: sep of
-- statement:
--   The Leaf QCQSInduct Pf construction uses the sep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafQCQSInductPf.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafQCQSInductPf.lean#L12-L13

import Definitions.hex_3f.hex_b2.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjFPPf
import Definitions.hex_f1.hex_62.Def_Development_EtaleCohomology_EtaleSheaves_LeafQCQSInductPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafQCQSInductPf

theorem LateralTheory.E.LeafQCQSInductPf.sep_of {X Y : Scheme.{0}} (g : Y ⟶ X) [IsOpenImmersion g] [X.IsSeparated] : Y.IsSeparated := by sorry
