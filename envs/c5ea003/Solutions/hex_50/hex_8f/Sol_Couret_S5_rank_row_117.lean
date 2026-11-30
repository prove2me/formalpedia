-- Prove2me | solution 1 for Couret.S5.rank_row_117
-- status  : ACCEPTED   (prove)
-- author  : @alexcour
-- created : 2026-11-08T20:08:16.920202+00:00
-- url     : https://prove2.me/submissions/1e781f24-9da7-4762-848b-7bbfaf26a1cd

import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
import Std
import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace Couret
namespace S5






theorem p2m_local_rank_row_117 : RankFacts 117 := by unfold RankFacts; decide +kernel










end S5
end Couret

theorem solution : Couret.S5.RankFacts (@OfNat.ofNat.{0} Nat (nat_lit 117) (instOfNatNat (nat_lit 117))) := @_root_.Couret.S5.p2m_local_rank_row_117

