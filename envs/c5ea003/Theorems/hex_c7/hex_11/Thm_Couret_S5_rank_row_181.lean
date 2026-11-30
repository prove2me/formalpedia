-- Prove2me | Theorems.hex_c7.hex_11.Thm_Couret_S5_rank_row_181
-- name    : Couret.S5.rank_row_181
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:11:35.524349+00:00
-- url     : https://prove2.me/theorems/c711ebc9-2138-47c7-9db6-e8b370f8672c
-- title:
--   Subproduct rank certificate for mask 181
-- statement:
--   Let $m=181$ be the fixed subproduct mask, let $r(m)$ be its tabulated rank, and let $S(m)$ be its support in the residue-code group $C_2\times C_4$, with identity $(0,0)$. For every residue code $g$, write $T_g(m)$ for the mask after adjoining that code. Then
--
--   $$r(m)\le5,\qquad r(m)=5\iff (0,0)\in S(m),\qquad \min(r(m)+1,5)\le r(T_g(m)).$$
--
--   The last assertion includes every code $g$ without restrictions. This certificate provides one row of the finite rank argument for the five-factor threshold.
-- source:
--   Alexandre Couret, Certified minimal memory for a divisor-residue presence observable modulo 30, https://zenodo.org/records/23989640; archive Couret_BC_MOD30_Companion_20261105.zip, SHA-256 9bb2678164c63a9e47c192093f5ce9deb1b7b74a1f1c8fecc77f305a408266a2; file source/S5/RankBlock11.lean, lines 12–12; source file SHA-256 beebb21d9e80a1812b276a77b823658ee8e852ee07a9149dbe0969b871d8273c; theorem Couret.S5.rank_row_181

import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
import Std
import Definitions.hex_a0.hex_7a.Def_Couret_RankBlock00_bd2f9788729f
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace Couret
namespace S5

theorem rank_row_181 : RankFacts 181 := by sorry











end S5
end Couret
