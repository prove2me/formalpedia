-- Prove2me | Theorems.hex_d5.hex_85.Thm_Couret_S5_rank_row_208
-- name    : Couret.S5.rank_row_208
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:12:10.389408+00:00
-- url     : https://prove2.me/theorems/d585304a-00b3-4276-97ba-e079a78573a8
-- title:
--   Subproduct rank certificate for mask 208
-- statement:
--   Let $m=208$ be the fixed subproduct mask, let $r(m)$ be its tabulated rank, and let $S(m)$ be its support in the residue-code group $C_2\times C_4$, with identity $(0,0)$. For every residue code $g$, write $T_g(m)$ for the mask after adjoining that code. Then
--
--   $$r(m)\le5,\qquad r(m)=5\iff (0,0)\in S(m),\qquad \min(r(m)+1,5)\le r(T_g(m)).$$
--
--   The last assertion includes every code $g$ without restrictions. This certificate provides one row of the finite rank argument for the five-factor threshold.
-- source:
--   Alexandre Couret, Certified minimal memory for a divisor-residue presence observable modulo 30, https://zenodo.org/records/23989640; archive Couret_BC_MOD30_Companion_20261105.zip, SHA-256 9bb2678164c63a9e47c192093f5ce9deb1b7b74a1f1c8fecc77f305a408266a2; file source/S5/RankBlock13.lean, lines 7–7; source file SHA-256 459ec068eceb18493966b260925716bbfcf7ed2d8dc30afa4c14f69b504a59fe; theorem Couret.S5.rank_row_208

import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
import Std
import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace Couret
namespace S5

theorem rank_row_208 : RankFacts 208 := by sorry
















end S5
end Couret
