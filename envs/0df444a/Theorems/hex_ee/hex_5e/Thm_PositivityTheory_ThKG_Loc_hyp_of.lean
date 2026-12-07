-- Prove2me | Theorems.hex_ee.hex_5e.Thm_PositivityTheory_ThKG_Loc_hyp_of
-- name    : PositivityTheory.ThKG.Loc.hyp_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:37:47.309828+00:00
-- url     : https://prove2.me/theorems/ee5ef0a7-3f3f-59d6-a7aa-a86fdc67ff36
-- title:
--   Loc: hyp of
-- statement:
--   The Loc construction uses the hyp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/HypOf.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/HypOf.lean#L13-L17

import Definitions.hex_4d.hex_38.Def_Development_WeilBound_ThetaLifts_LocalTheory_StepFacEq
import Definitions.hex_16.hex_4f.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CuspidalClassOfWeilConvergence
import Definitions.hex_3c.hex_90.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Kills0Of
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_bd.hex_77.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PolDense
import Definitions.hex_a9.hex_d7.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviEx
import Definitions.hex_a9.hex_da.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ActsEx
import Definitions.hex_11.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_HypOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open GlobalTheory.ThK PositivityTheory.ThKF

theorem PositivityTheory.ThKG.Loc.hyp_of (hT : ThetaBasic) (hW : WeilConv) (hS : SoCont) (hD : KDecay) (hC : KCoinv) (hK : Kills) (hO : ArchOp) (hL : ArchLie)
    (hU : ArchUniq) (hE : SplitEx) (hI : SplitInv2) (h0 : EvZero) (hF : FacNe) : Hyp := by sorry
