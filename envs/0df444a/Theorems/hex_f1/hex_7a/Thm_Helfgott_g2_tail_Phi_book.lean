-- Prove2me | Theorems.hex_f1.hex_7a.Thm_Helfgott_g2_tail_Phi_book
-- name    : Helfgott.g2_tail_Phi_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T14:02:45.817214+00:00
-- url     : https://prove2.me/theorems/f17a5a4c-279c-5b49-adc1-f6adcd2ab59c
-- title:
--   G2 tail walk: the value of $\mathrm{Phi}$
-- statement:
--   [H, (5.31)] First half of the G2 tail kernel check (the companion of `Helfgott.g2_tail_ok_book`). With $X=10^4$, $K=11815$, $m(k)=\sum_{n\le k}\mu(n)/n$, the walk keeps the upper accumulator $\mathrm{Phi}$ for $10^{24}\sum_{j<k}m(j)^2\log(1+1/j)$ over $k=1,\dots,K-1$. The claim is that its final value is exactly $\mathrm{Phi}=814940993196246650988643$, i.e. the constant $c_P$ used by the tail bound.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Section 5.1, estimate (5.31) (G2Tail computation)

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore

namespace Helfgott

open TernaryGoldbach.MinorArcs.G2TailNum

theorem g2_tail_Phi_book : sV.Phi = 814940993196246650988643 := by sorry

end Helfgott
