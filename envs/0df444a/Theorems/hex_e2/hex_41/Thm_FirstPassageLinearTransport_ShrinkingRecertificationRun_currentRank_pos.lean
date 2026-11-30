-- Prove2me | Theorems.hex_e2.hex_41.Thm_FirstPassageLinearTransport_ShrinkingRecertificationRun_currentRank_pos
-- name    : FirstPassageLinearTransport.ShrinkingRecertificationRun.currentRank_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:12:44.813916+00:00
-- url     : https://prove2.me/theorems/e2411b98-b785-47b9-9216-9e3e6d9b50be
-- title:
--   Shrinking Recertification Run: current Rank pos
-- statement:
--   The Shrinking Recertification Run construction uses the current Rank pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/ShrinkingBarrierRun.lean#L133-L155
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/ShrinkingBarrierRun.lean#L133-L155

import Definitions.hex_5c.hex_87.Def_FirstPassageLinearTransport_ShrinkingBarrierCore
import Definitions.hex_7c.hex_88.Def_FirstPassageLinearTransport_TwoRegimeClock
import Definitions.hex_24.hex_54.Def_FirstPassageLinearTransport_ShrinkingBarrierRun
import Theorems.hex_27.hex_08.Thm_FirstPassageLinearTransport_RecertificationRun_currentRank_pos

set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real
noncomputable section

theorem FirstPassageLinearTransport.ShrinkingRecertificationRun.currentRank_pos
    {P : ShrinkingBarrierRunData} {M S n elapsed q : ℕ}
    (hrun : ShrinkingRecertificationRun P M S n elapsed q) :
    0 < q := by sorry
