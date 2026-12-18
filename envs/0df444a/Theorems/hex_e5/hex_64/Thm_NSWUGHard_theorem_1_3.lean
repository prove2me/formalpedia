-- Prove2me | Theorems.hex_e5.hex_64.Thm_NSWUGHard_theorem_1_3
-- name    : NSWUGHard.theorem_1_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:50.716037+00:00
-- url     : https://prove2.me/theorems/e5642ef1-25e3-5c84-b73c-0cc3ce97dde4
-- title:
--   Theorem 1.3 — UG-hardness of approximating max GAP within 145/129 − ε
-- statement:
--   Assuming the Unique Games Conjecture (Conjecture 2.1), for every real $\varepsilon>0$ it is NP-hard to approximate the max generalized assignment problem (maximize $\sum_iv_i(X_i)$ over allocations with $\sum_{g\in X_i}s_g\le c_i$) with additive (nonnegative, rational) valuations, sizes and capacities by a factor better than $145/129-\varepsilon\approx1.124$: there are constants $c,s$ with $s>0$ and $c\ge(145/129-\varepsilon)s$ such that distinguishing $\mathrm{OPT}\ge c$ from $\mathrm{OPT}\le s$ is NP-hard.
--
--   Differences from the source:
--   - reading: "assuming the unique games conjecture" → hypothesis UGC = Conjecture 2.1 as printed on p. 8 (bi-regular graphs, YES with (1 − δ)|A| fully satisfied left nodes, NO with < δ fraction satisfiable); reason: this is the version of the conjecture the paper states and uses
--   - reading: "NP-hard to approximate the max generalized assignment problem by a factor better than 145/129 − ε" → NP-hardness of the gap problem (max over feasible allocations) OPT ≥ c versus OPT ≤ s for constants s > 0 and c ≥ (145/129 − ε)·s; reason: the proof (pp. 21-23) produces constant thresholds 145/81 − ε and 129/81 + 5ε; an algorithm with a better ratio would decide the gap problem
--   - encoding: NP-hardness, instances with rational values → PromiseNPHard: Karp reductions from every NP language (published CookPvsNP one-tape machines) into binary encodings of instances with nonnegative rational data; reason: standard formalization of "NP-hard to distinguish"; same instances
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Theorem 1.3, p. 4 (PDF 4); restated p. 21

import Mathlib
import Definitions.hex_26.hex_4a.Def_NSWUGHard_Approx
import Definitions.hex_6c.hex_98.Def_NSWUGHard_UGC

noncomputable section
open Classical

namespace NSWUGHard

/-- **Theorem 1.3** (arXiv:2605.27098v2, p. 4). Assuming the Unique Games Conjecture
(Conjecture 2.1), for every `ε > 0` it is NP-hard to approximate max GAP (maximize `USW` over
allocations respecting sizes and capacities) on additive (nonnegative, rational) instances by a
factor better than `145/129 − ε`: there are constants `c ≥ (145/129 − ε)·s` and `s > 0` such that
distinguishing `OPT ≥ c` from `OPT ≤ s` is NP-hard. -/
theorem theorem_1_3 (hUGC : UGC) (ε : ℝ) (hε : 0 < ε) :
    GAPHardToApprox ((145 / 129 : ℝ) - ε) := by sorry

end NSWUGHard
