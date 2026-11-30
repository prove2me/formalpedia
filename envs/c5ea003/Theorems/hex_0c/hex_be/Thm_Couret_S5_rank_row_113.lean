-- Prove2me | Theorems.hex_0c.hex_be.Thm_Couret_S5_rank_row_113
-- name    : Couret.S5.rank_row_113
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:08:08.18258+00:00
-- url     : https://prove2.me/theorems/0cbe0a4c-b769-4673-9570-072504592eb3
-- title:
--   Subproduct rank certificate for mask 113
-- statement:
--   Let $m=113$ be the fixed subproduct mask, let $r(m)$ be its tabulated rank, and let $S(m)$ be its support in the residue-code group $C_2\times C_4$, with identity $(0,0)$. For every residue code $g$, write $T_g(m)$ for the mask after adjoining that code. Then
--
--   $$r(m)\le5,\qquad r(m)=5\iff (0,0)\in S(m),\qquad \min(r(m)+1,5)\le r(T_g(m)).$$
--
--   The last assertion includes every code $g$ without restrictions. This certificate provides one row of the finite rank argument for the five-factor threshold.
-- source:
--   Alexandre Couret, Certified minimal memory for a divisor-residue presence observable modulo 30, https://zenodo.org/records/23989640; archive Couret_BC_MOD30_Companion_20261105.zip, SHA-256 9bb2678164c63a9e47c192093f5ce9deb1b7b74a1f1c8fecc77f305a408266a2; file source/S5/RankBlock07.lean, lines 8–8; source file SHA-256 ffd8b4dce78a275163f5d9d787e9eb3a316a119a06cc46ad8a7fa891a1e6d16a; theorem Couret.S5.rank_row_113

import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
import Std
import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace Couret
namespace S5

theorem rank_row_113 : RankFacts 113 := by sorry















end S5
end Couret
