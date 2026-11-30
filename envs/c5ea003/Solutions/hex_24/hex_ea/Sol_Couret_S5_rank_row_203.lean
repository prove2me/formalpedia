-- Prove2me | solution 1 for Couret.S5.rank_row_203
-- status  : ACCEPTED   (prove)
-- author  : @alexcour
-- created : 2026-11-08T20:12:07.004961+00:00
-- url     : https://prove2.me/submissions/4af83006-7c87-4fb7-bda8-8fb30e883ace

import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
import Std
import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace Couret
namespace S5












theorem p2m_local_rank_row_203 : RankFacts 203 := by unfold RankFacts; decide +kernel




end S5
end Couret

theorem solution : Couret.S5.RankFacts (@OfNat.ofNat.{0} Nat (nat_lit 203) (instOfNatNat (nat_lit 203))) := @_root_.Couret.S5.p2m_local_rank_row_203

