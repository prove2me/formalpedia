-- Prove2me | solution 1 for Couret.S5.rank_row_15
-- status  : ACCEPTED   (prove)
-- author  : @alexcour
-- created : 2026-11-08T20:10:25.44051+00:00
-- url     : https://prove2.me/submissions/dacaacd8-6d23-4923-ac01-56a672132b5a

import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
import Std
import Definitions.hex_bb.hex_b2.Def_Couret_RankData_b110b8255ff4
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace Couret
namespace S5
















theorem p2m_local_rank_row_15 : RankFacts 15 := by unfold RankFacts; decide +kernel
end S5
end Couret

theorem solution : Couret.S5.RankFacts (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) := @_root_.Couret.S5.p2m_local_rank_row_15

