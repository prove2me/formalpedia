-- Prove2me | Theorems.hex_e9.hex_6a.Thm_StrictBoundedRuns_strict_orbit_unbounded_iff_collatz_unbounded
-- name    : StrictBoundedRuns.strict_orbit_unbounded_iff_collatz_unbounded
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T23:21:43.032483+00:00
-- url     : https://prove2.me/theorems/e96a0024-cace-5d81-8788-968c6355f7af
-- title:
--   A strict orbit is unbounded exactly when the ordinary Collatz orbit is
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`: $x$ native and every guard along $w$ holds) and $K(w)=\sum_{a\in w}b_a$ (`wordClock`) from `collatzStrictBoundedRuns`.
--
--   **Theorem.** Let $x$ have an infinite strict itinerary $e$ with cut states $x_n=\mathrm{walk}(e_0\dots e_{n-1},x)$. Then
--
--   $$\big(\forall N\,\exists n,\ N<x_n\big)\iff\big(\forall N\,\exists k,\ N<T^{k}(L(x))\big).$$
--
--   A bounded strict orbit bounds all ordinary steps in between (the growth within a packet is controlled), and conversely the cuts form a subsequence of the ordinary orbit.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR12.lean, sha256 3100171a595cbaa333df840e2cd3740946038aa2a82fde9b16fa695717189c7c. Original formalization of this contribution; no external source. Theorem strict_orbit_unbounded_iff_collatz_unbounded.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_47.hex_a4.Def_collatzStrictBoundedRunsEmbedding

namespace StrictBoundedRuns

theorem strict_orbit_unbounded_iff_collatz_unbounded
    {x : ℕ} {e : ℕ → Letter} (h : InfiniteItinerary x e) :
    (∀ N : ℕ, ∃ n, N < itineraryState e x n) ↔
      (∀ N : ℕ, ∃ k, N < (collatzT^[k]) (collatzL x)) := by sorry

end StrictBoundedRuns
