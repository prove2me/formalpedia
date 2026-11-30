-- Prove2me | Theorems.hex_ec.hex_1e.Thm_LateralTheory_E_LeafPairFPPf_pairDescent_of_objects_morphisms
-- name    : LateralTheory.E.LeafPairFPPf.pairDescent_of_objects_morphisms
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:15.779548+00:00
-- url     : https://prove2.me/theorems/ec1e3014-eccc-5cdc-a0df-ea8df2678ba2
-- title:
--   Leaf Pair FPPf: pair Descent of objects morphisms
-- statement:
--   The Leaf Pair FPPf construction uses the pair Descent of objects morphisms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPairFPPf.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPairFPPf.lean#L37-L42

import Definitions.hex_12.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendFPPf
import Definitions.hex_e9.hex_d7.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairFPPf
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
  LateralTheory.E.LeafDescendFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafPairFPPf

theorem LateralTheory.E.LeafPairFPPf.pairDescent_of_objects_morphisms (hO : LeafObjFP) (hM : LeafMapFP) : LeafPairFP := by sorry
