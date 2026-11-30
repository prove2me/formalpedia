-- Prove2me | Theorems.hex_e1.hex_ef.Thm_HypergraphUnreliability_FPRAS_Discrete_implementation_cost
-- name    : HypergraphUnreliability.FPRAS.Discrete.implementation_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:46:36.031795+00:00
-- url     : https://prove2.me/theorems/e1efed8d-9b76-54ab-9096-b3b0abfe1728
-- title:
--   Discrete sampler: polynomial time and random bits on a fair-bit machine
-- statement:
--   The discrete protected-pair sampler (definition `HypergraphUnreliability_FPRAS_DiscreteSampler`) runs on one fair-bit machine within one polynomial bound.
--
--   There are a fair-bit machine $M$ (a finite multi-stack Turing machine with one extra stack holding the random tape) and a polynomial $P$, both fixed before the inputs, such that for every valid input $x$ of Theorem 1.1, with resource size $s$ (the encoding length plus $\lceil\varepsilon^{-1}\rceil$ plus $1+\lceil\log_2(1/\delta)\rceil$):
--
--   1. the sampler's fixed bit budget is at most $P(s)$;
--   2. for every tape of more than $P(s)$ fair bits, $M$ halts on the encoded input within $P(s)$ steps, uses at most $P(s)$ tape bits, and writes a fraction $\hat u$ (with positive denominator) whose value is the sampler's output on that tape.
--
--   This is the running-time and random-bit half of Theorem 1.1 for this algorithm. The bounds hold for every random outcome, not merely in expectation.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, Theorem 1.1 (p. 2) and its proof (pp. 15-16), here for the discrete sampler HypergraphUnreliability_FPRAS_DiscreteSampler.

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS

theorem Discrete.implementation_cost :
    ∃ (M : CoinMachine) (P : Polynomial ℕ), ∀ x : RawInstance, x.Valid →
      Discrete.totalBits x ≤ P.eval x.resourceSize ∧
      ∀ (T : ℕ), P.eval x.resourceSize < T → ∀ ω : Fin T → Bool,
        ∃ û : Frac, 0 < û.den ∧ û.val = Discrete.output x (tapeBit ω) ∧
          M.RunsWithin x.encode (tapeList ω) (P.eval x.resourceSize) (fracCode û) := by sorry

end HypergraphUnreliability.FPRAS
