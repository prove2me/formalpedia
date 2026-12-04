-- Prove2me | Theorems.hex_ee.hex_2e.Thm_StrictBoundedRuns_strict_cycle_iff_collatz_cycle
-- name    : StrictBoundedRuns.strict_cycle_iff_collatz_cycle
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T23:21:42.838731+00:00
-- url     : https://prove2.me/theorems/ee2e03b3-2b90-5b8c-994b-ee31abd6958d
-- title:
--   Strict cycles correspond to ordinary Collatz cycles
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`: $x$ native and every guard along $w$ holds) and $K(w)=\sum_{a\in w}b_a$ (`wordClock`) from `collatzStrictBoundedRuns`.
--
--   **Theorem.** Let $x$ have an infinite strict itinerary $e$. Then $x$ lies on a strict cycle (`OnStrictCycle`: some nonempty successful word returns $x$ to $x$) if and only if the ordinary shortcut orbit of $L(x)$ returns: $\exists p>0,\ T^{p}(L(x))=L(x)$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR12.lean, sha256 3100171a595cbaa333df840e2cd3740946038aa2a82fde9b16fa695717189c7c. Original formalization of this contribution; no external source. Theorem strict_cycle_iff_collatz_cycle.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_47.hex_a4.Def_collatzStrictBoundedRunsEmbedding

namespace StrictBoundedRuns

theorem strict_cycle_iff_collatz_cycle
    {x : ℕ} {e : ℕ → Letter} (h : InfiniteItinerary x e) :
    OnStrictCycle x ↔
      ∃ p : ℕ, 0 < p ∧ (collatzT^[p]) (collatzL x) = collatzL x := by sorry

end StrictBoundedRuns
