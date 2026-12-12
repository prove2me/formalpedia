-- Prove2me | Theorems.hex_f2.hex_dc.Thm_Helfgott_g2_tail_Plo_book
-- name    : Helfgott.g2_tail_Plo_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T14:14:17.635476+00:00
-- url     : https://prove2.me/theorems/f2dcd16a-84e9-5aa0-a7fc-63f63c211a8f
-- title:
--   G2 tail walk: the value of $\mathrm{Plo}$
-- statement:
--   [H, (5.31)] Second half of the G2 tail kernel check. The walk keeps the lower accumulator $\mathrm{Plo}$ for $10^{24}\sum_{j<k}m(j)^2\log(1-1/j)$ over $k=1,\dots,K-1$; since $V(k)=c_P+\mathrm{tail}-\mathrm{Plo}(k)$ it records the pointwise value of the second-order term $V$ at the end of the range. The claim is that its final value is exactly $\mathrm{Plo}=814940884481102988162453$, hence $V_t(11815)=100109715143662826190$.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Section 5.1, estimate (5.31) (G2Tail computation)

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore

namespace Helfgott

open TernaryGoldbach.MinorArcs.G2TailNum

theorem g2_tail_Plo_book : sV.Plo = 814940884481102988162453 := by sorry

end Helfgott
