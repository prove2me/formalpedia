-- Prove2me | Theorems.hex_ee.hex_9c.Thm_PositivityTheory_Sph_sphFun_of_modSt
-- name    : PositivityTheory.Sph.sphFun_of_modSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:27:03.092653+00:00
-- url     : https://prove2.me/theorems/ee9ca78d-9913-5d33-ac7b-bae37206ae1e
-- title:
--   Sph: sph Fun of mod St
-- statement:
--   The Sph construction uses the sph Fun of mod St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunTop.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunTop.lean#L13-L14

import Definitions.hex_e7.hex_0e.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunAsm
import Definitions.hex_b4.hex_64.Def_Development_WeilBound_ThetaLifts_SphericalLattices_UnitLiftSt
import Definitions.hex_e4.hex_b9.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunAvg
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
import Definitions.hex_af.hex_77.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunSieg
import Definitions.hex_ba.hex_c9.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunEvInv
import Definitions.hex_8d.hex_dc.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunChar
import Definitions.hex_26.hex_88.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunFin
import Definitions.hex_a4.hex_c4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_InvMemKgKCart2
import Definitions.hex_06.hex_bc.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Sph

theorem PositivityTheory.Sph.sphFun_of_modSt (hM : ModSt) : SphFun := by sorry
