-- Prove2me | Theorems.hex_f7.hex_f3.Thm_LateralTheory_E_QuasiFiniteDescent_goal_of
-- name    : LateralTheory.E.QuasiFiniteDescent.goal_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:10:00.888391+00:00
-- url     : https://prove2.me/theorems/f7f3249a-3fac-5c2f-a91e-c7da409e010b
-- title:
--   Quasi Finite Descent: goal of
-- statement:
--   The Quasi Finite Descent construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafReducedSmooth.lean#L62-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafReducedSmooth.lean#L62-L74

import Definitions.hex_1f.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_CurveThroughGenericPointSpreadsToSmoothProperFamily2
import Definitions.hex_23.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendVCut
import Definitions.hex_5b.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendChainPf
import Definitions.hex_24.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LeafReducedSmooth
import Theorems.hex_e0.hex_fd.Thm_LateralTheory_E_E4_goal_of
import Theorems.hex_8a.hex_89.Thm_LateralTheory_E_LeafDescendVCut_goal_of
import Theorems.hex_17.hex_05.Thm_LateralTheory_E_LeafGeoCut_goal_of
import Theorems.hex_7f.hex_a7.Thm_LateralTheory_E_LeafGeoVCut_goal_of
import Theorems.hex_e4.hex_92.Thm_LateralTheory_E_LeafGeoVV2Cut_goal_of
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
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.QuasiFiniteDescent

theorem LateralTheory.E.QuasiFiniteDescent.goal_of (hQ : LeafQFOmega) (hP : LeafDescendPreMap) (hS : LeafSpreadQF) (hI : LeafIrred)
    (hR : LeafReducedSmooth) (hD : LeafDimBound) : LateralTheory.E.LeafGeoVV2Cut.LeafDescendQF := by sorry
