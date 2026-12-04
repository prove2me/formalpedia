-- Prove2me | Theorems.hex_f1.hex_fa.Thm_StrictBoundedRuns_PeriodCutoff_least_period_gt_59270080073721
-- name    : StrictBoundedRuns.PeriodCutoff.least_period_gt_59270080073721
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T19:18:04.38434+00:00
-- url     : https://prove2.me/theorems/f1faa4b5-2bd9-5ddb-8147-45cf97350893
-- title:
--   A strict guarded cycle has least period greater than 59270080073721
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, and the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds) from `collatzStrictBoundedRuns`, with the cut states $x_i=\mathrm{walk}(w_{<i},x)$.
--
--   **Theorem.** Let $w$ be a nonempty word successful from $x$ with $\mathrm{walk}(w,x)=x$, and suppose no shorter nonempty word successful from $x$ returns to $x$. Then
--
--   $$|w|\ >\ 59270080073721.$$
--
--   So every native strict cycle has least period above $5.9\cdot 10^{13}$. The proof needs no census of small cycles.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR10.lean, sha256 0447066a89fcb97baa0c7c18cdc77eaba613a84ad96afb0c11f18bb5538f32df. Original formalization of this contribution; no external source. Theorem StrictBoundedRuns.PeriodCutoff.least_period_gt_59270080073721.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_7b.hex_e5.Def_collatzStrictBoundedRunsDefect

namespace StrictBoundedRuns

namespace PeriodCutoff

theorem least_period_gt_59270080073721
    {w : List Letter} {x : ℕ} (hw : Successful w x) (hne : w ≠ [])
    (hclose : walk w x = x)
    (hshort : ∀ v : List Letter, Successful v x → v ≠ [] →
      v.length < w.length → walk v x ≠ x) :
    59270080073721 < w.length := by sorry

end PeriodCutoff

end StrictBoundedRuns
