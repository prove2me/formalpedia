-- Prove2me | Theorems.hex_dc.hex_3c.Thm_LateralTheory_E_LeafSpreadSmoothAffSmPf_leafAvoidConstructible_of
-- name    : LateralTheory.E.LeafSpreadSmoothAffSmPf.leafAvoidConstructible_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:08:52.693034+00:00
-- url     : https://prove2.me/theorems/dc3c8520-a807-5f7c-bbb9-c278b5e9161d
-- title:
--   Leaf Spread Smooth Aff Sm Pf: leaf Avoid Constructible of
-- statement:
--   The Leaf Spread Smooth Aff Sm Pf construction uses the leaf Avoid Constructible of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmoothAffSmPf.lean#L116-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmoothAffSmPf.lean#L116-L120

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

theorem LateralTheory.E.LeafSpreadSmoothAffSmPf.leafAvoidConstructible_of (hN : LeafGenericNbhd) : LeafAvoidConstructible := by sorry
