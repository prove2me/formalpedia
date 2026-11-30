-- Prove2me | Theorems.hex_e2.hex_b2.Thm_AnonymousDirectedCounting_Exact_core_upper_bound
-- name    : AnonymousDirectedCounting.Exact.core_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:10:43.964053+00:00
-- url     : https://prove2.me/theorems/e2b241fc-1652-5a70-8661-948fc1d3a11c
-- title:
--   Theorem 1 (termination part): the core algorithm halts all agents at $2n-1$
-- statement:
--   This is the termination and correctness part of Theorem 1 (the core algorithm).
--
--   Let $G$ be an admissible dynamic network on $n\ge1$ agents with $\ell\ge1$ leaders. In the core algorithm every agent builds its vista and, at each round $t=2m-1$ with $m\ge\ell$, runs the candidate test on candidate $m$ with final level $\mathcal L_m$; it outputs $m$ and halts as soon as the test accepts. Then all agents output $n$ simultaneously at round
--   $$
--   2n-1,
--   $$
--   and no agent produces an output at any earlier round.
--
--   This is the round-complexity half of Theorem 1; together with the polynomial local-computation clause it gives the full theorem.
--
--   **Formalization Note** `SimultaneousCountingAt coreProtocol G (2 * n - 1)` says that $1\le 2n-1$, that every agent's output cell is empty at all rounds before $2n-1$, and that it equals `some n` at round $2n-1$.
-- source:
--   Di Luna, Viglietta, Computation in Anonymous Directed Dynamic Networks, STOC 2027 submission #455, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/455.pdf, printed p. 8 (PDF p. 10), Theorem 1 (first sentence: all agents output n and terminate at round 2n-1)

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Definitions.hex_b3.hex_23.Def_AnonymousDirectedCounting_Exact_LocalCost

set_option autoImplicit false

namespace AnonymousDirectedCounting.Exact

theorem core_upper_bound :
    ∀ (n : ℕ) (G : NetworkModel n), Admissible G →
      SimultaneousCountingAt coreProtocol G (2 * n - 1) := by sorry

end AnonymousDirectedCounting.Exact
