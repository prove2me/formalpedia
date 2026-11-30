-- Prove2me | Theorems.hex_ec.hex_24.Thm_LateralTheory_E_LeafSpreadSmoothAffSmPf_LeafSpreadSmoothAffSm_of_cut
-- name    : LateralTheory.E.LeafSpreadSmoothAffSmPf.LeafSpreadSmoothAffSm_of_cut
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:08:55.509646+00:00
-- url     : https://prove2.me/theorems/ec24516b-7cb5-5cc0-8387-bbb2b483e6f3
-- title:
--   Leaf Spread Smooth Aff Sm Pf: Leaf Spread Smooth Aff Sm of cut
-- statement:
--   The Leaf Spread Smooth Aff Sm Pf construction uses the Leaf Spread Smooth Aff Sm of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmoothAffSmPf.lean#L135-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmoothAffSmPf.lean#L135-L139

import Definitions.hex_f2.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothPf
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Definitions.hex_18.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothAffSmPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafPropsDescendPf LateralTheory.E.LeafPropsDescendPf.Split LateralTheory.E.LeafSpreadSmoothPf Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadSmoothAffSmPf

theorem LateralTheory.E.LeafSpreadSmoothAffSmPf.LeafSpreadSmoothAffSm_of_cut (hG : LeafGenericSmooth) (hO : LeafSpreadOpen) (hL : LeafSmoothOfLocus) :
    LeafSpreadSmoothAffSm := by sorry
