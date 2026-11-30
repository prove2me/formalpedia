-- Prove2me | Theorems.hex_f1.hex_4c.Thm_LateralTheory_E_HensCut_goal_of
-- name    : LateralTheory.E.HensCut.goal_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:14:33.093572+00:00
-- url     : https://prove2.me/theorems/f14c57c0-6b43-52f1-a4ce-ab3d2a027b52
-- title:
--   Hens Cut: goal of
-- statement:
--   The Hens Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HensCut.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HensCut.lean#L39-L48

import Definitions.hex_e1.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_QuotAcycCut
import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Theorems.hex_65.hex_de.Thm_LateralTheory_E_QuotAcycCut_goal_of
import Theorems.hex_86.hex_ad.Thm_LateralTheory_E_t_E2Cut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.HensCut

theorem LateralTheory.E.HensCut.goal_of (_hL : LocAIC) (_hM : MonicSplits) (_hI : IdemPart) (hC : ColimHens) (hD : PartDiag) :
    LateralTheory.E.QuotAcycCut.Hens := by sorry
