-- Prove2me | Theorems.hex_e4.hex_92.Thm_LateralTheory_E_LeafGeoVV2Cut_goal_of
-- name    : LateralTheory.E.LeafGeoVV2Cut.goal_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:04:43.410362+00:00
-- url     : https://prove2.me/theorems/e492a596-42d1-59b3-bcb1-107d541f836b
-- title:
--   Leaf Geo VV2 Cut: goal of
-- statement:
--   The Leaf Geo VV2 Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveThroughGenericPointSpreadsToSmoothProperFamily2.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveThroughGenericPointSpreadsToSmoothProperFamily2.lean#L102-L104

import Definitions.hex_15.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadVCut
import Definitions.hex_1f.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_CurveThroughGenericPointSpreadsToSmoothProperFamily2
import Theorems.hex_e0.hex_fd.Thm_LateralTheory_E_E4_goal_of
import Theorems.hex_17.hex_05.Thm_LateralTheory_E_LeafGeoCut_goal_of
import Theorems.hex_7f.hex_a7.Thm_LateralTheory_E_LeafGeoVCut_goal_of
import Theorems.hex_33.hex_2e.Thm_LateralTheory_E_LeafSpreadVCut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafGeoVCut
open LateralTheory LateralTheory.E LateralTheory.E.LeafGeoVV2Cut

theorem LateralTheory.E.LeafGeoVV2Cut.goal_of (hC : LeafCurveV) (hD : LeafDescendQF) (hB : LateralTheory.E.LeafSpreadVCut.LeafCloseB)
    (hE : LeafExtendZMT) : LateralTheory.E.LeafGeoCut.LeafGeoV := by sorry
