-- Prove2me | Theorems.hex_e6.hex_04.Thm_StrictBoundedRuns_returnDefect_bound
-- name    : StrictBoundedRuns.returnDefect_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T19:18:06.01761+00:00
-- url     : https://prove2.me/theorems/e6041bbb-01b6-57ac-9d35-c35337595ac3
-- title:
--   Return defect of a neutral orbit segment rooted at its minimum
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, and the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds) from `collatzStrictBoundedRuns`, with the cut states $x_i=\mathrm{walk}(w_{<i},x)$.
--
--   **Theorem.** Let $w$ be successful from $x$, with $x\le x_i$ for all cuts $i<|w|$, $x\le\mathrm{walk}(w,x)$, pairwise distinct cut states $x_i$ for $i<|w|$, and $\sum_{a\in w}\log\mu_a\le 0$, where $\mu_A=3^7/2^{11}$ and $\mu_B=3^{10}/2^{16}$. With $K=\tfrac{7}{81}\cdot 4\cdot 2^{101}$ (`returnDefectConstant`),
--
--   $$0\ \le\ \frac{\mathrm{walk}(w,x)-x}{5}\ \le\ \frac{K e^{K}}{5}\,x^{149/2000}.$$
--
--   A slope-neutral segment that starts at its minimum can rise only by a power-saving amount $O(x^{149/2000})$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR10.lean, sha256 0447066a89fcb97baa0c7c18cdc77eaba613a84ad96afb0c11f18bb5538f32df. Original formalization of this contribution; no external source. Theorem StrictBoundedRuns.returnDefect_bound.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_7b.hex_e5.Def_collatzStrictBoundedRunsDefect

namespace StrictBoundedRuns

theorem returnDefect_bound
    {w : List Letter} {x : ℕ}
    (hw : Successful w x)
    (hmin : ∀ i < w.length, x ≤ oneOrbitCutState w x i)
    (hend : x ≤ walk w x)
    (hdist : ∀ ⦃i j : ℕ⦄, i < w.length → j < w.length →
      oneOrbitCutState w x i = oneOrbitCutState w x j → i = j)
    (hneutral : returnDefectLogMultiplier w ≤ 0) :
    0 ≤ ((walk w x : ℝ) - (x : ℝ)) / 5 ∧
      ((walk w x : ℝ) - (x : ℝ)) / 5 ≤
        (returnDefectConstant * Real.exp returnDefectConstant / 5) *
          (x : ℝ) ^ r17Exponent := by sorry

end StrictBoundedRuns
