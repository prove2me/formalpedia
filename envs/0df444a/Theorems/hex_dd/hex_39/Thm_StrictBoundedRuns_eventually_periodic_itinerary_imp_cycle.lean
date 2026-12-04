-- Prove2me | Theorems.hex_dd.hex_39.Thm_StrictBoundedRuns_eventually_periodic_itinerary_imp_cycle
-- name    : StrictBoundedRuns.eventually_periodic_itinerary_imp_cycle
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T16:01:45.337316+00:00
-- url     : https://prove2.me/theorems/dd39509f-10bb-5ea8-8880-5af97eede454
-- title:
--   An eventually periodic infinite guarded itinerary forces its start onto a strict cycle
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, and the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds) from `collatzStrictBoundedRuns`, and the objects of the bundle `collatzStrictBoundedRunsOrbit`.
--
--   **Theorem.** Let $e:\mathbb{N}\to\{A,B\}$ be an infinite itinerary from $x$ (every finite prefix of $e$ is successful from $x$), and suppose $e$ is eventually periodic. Then there is a nonempty word $w$ successful from $x$ with
--
--   $$\mathrm{walk}(w,x)=x.$$
--
--   Since guarded steps have unique guarded predecessors, eventual periodicity of the letters propagates back to the start, so $x$ itself is a cycle point.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR7.lean, sha256 57f22377b81ecd60c62e5f31791a4ef0272ecd247c4c0495d9bd4adbd35cec78 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem eventually_periodic_itinerary_imp_cycle.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_d6.hex_44.Def_collatzStrictBoundedRunsOrbit

namespace StrictBoundedRuns

theorem eventually_periodic_itinerary_imp_cycle
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hperiodic : EventuallyPeriodicItinerary e) :
    ∃ w : List Letter,
      w ≠ [] ∧ Successful w x ∧ walk w x = x := by sorry

end StrictBoundedRuns
