-- Prove2me | solution 1 for Couret.S5.rank_row_72
-- status  : ACCEPTED   (prove)
-- author  : @alexcour
-- created : 2026-11-08T20:15:16.590306+00:00
-- url     : https://prove2.me/submissions/854152af-2e19-4213-9e71-2926408cc9a7

import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
import Std
import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace Couret
namespace S5









theorem p2m_local_rank_row_72 : RankFacts 72 := by unfold RankFacts; decide +kernel







end S5
end Couret

theorem solution : Couret.S5.RankFacts (@OfNat.ofNat.{0} Nat (nat_lit 72) (instOfNatNat (nat_lit 72))) := @_root_.Couret.S5.p2m_local_rank_row_72

