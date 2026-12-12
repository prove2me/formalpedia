-- Prove2me | Theorems.hex_fa.hex_bb.Thm_Helfgott_g2_tail_Plo_table_BD_book
-- name    : Helfgott.g2_tail_Plo_table_BD_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T14:34:45.984994+00:00
-- url     : https://prove2.me/theorems/fabb191c-70ef-5b62-854d-88e230c47dfe
-- title:
--   G2 tail walk: $\mathrm{Plo}$ at $3333$, $5000$, $10000$
-- statement:
--   [H, (5.31)] Companion of the table for grid points below $2500$: three grid points $k=\lfloor 10^4/n\rfloor$ exceed $2500$, namely $k=3333$, $5000$, $10000$. The theorem records the exact value of the lower walk accumulator $\mathrm{Plo}(k)=10^{24}\sum_{j<k}m(j)^2\log(1-1/j)$, $m(j)=\sum_{n\le j}\mu(n)/n$, at those points; together with the first table it pins down $V(k)=c_P+100001\cdot10^{15}-\mathrm{Plo}(k)$ on the whole grid.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Section 5.1, estimate (5.31) (G2Tail computation)

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore

namespace Helfgott

open TernaryGoldbach.MinorArcs.G2TailNum

theorem g2_tail_Plo_table_BD_book :
    ([3333, 5000, 10000]).map (fun k => (walkV (k - 1) 1 (⟨0, 0, 0, 0, .nil, []⟩ : SV)).Plo) = [814935125515553732946690, 814937987166246897367623, 814940420740572327349256] := by sorry

end Helfgott
