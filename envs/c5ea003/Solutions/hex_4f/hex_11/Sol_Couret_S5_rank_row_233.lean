-- Prove2me | solution 1 for Couret.S5.rank_row_233
-- status  : ACCEPTED   (prove)
-- author  : @alexcour
-- created : 2026-11-08T20:13:20.948811+00:00
-- url     : https://prove2.me/submissions/fe6acc8a-f235-4798-bb0e-d7f5d77bd124

import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
import Std
import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace Couret
namespace S5










theorem p2m_local_rank_row_233 : RankFacts 233 := by unfold RankFacts; decide +kernel






end S5
end Couret

theorem solution : Couret.S5.RankFacts (@OfNat.ofNat.{0} Nat (nat_lit 233) (instOfNatNat (nat_lit 233))) := @_root_.Couret.S5.p2m_local_rank_row_233

