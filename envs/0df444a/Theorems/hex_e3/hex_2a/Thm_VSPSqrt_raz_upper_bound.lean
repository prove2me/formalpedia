-- Prove2me | Theorems.hex_e3.hex_2a.Thm_VSPSqrt_raz_upper_bound
-- name    : VSPSqrt.raz_upper_bound
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:37:54.497028+00:00
-- url     : https://prove2.me/theorems/e32ad6a8-e007-5904-baab-3c02838e8680
-- title:
--   Raz's upper bound — $R_{1/3}(\mathrm{VSP}_n)=O(\sqrt n)$
-- statement:
--   There is an absolute constant $C>0$ such that for every even $n\ge2$,
--   $$R_{1/3}(\mathrm{VSP}_n)\le C\sqrt n .$$
--   That is, some public-coin protocol with jointly measurable messages and worst-case cost at most $C\sqrt n$ solves $\mathrm{VSP}_n$ with error at most $1/3$ on every promised input.
--
--   This is the upper half of Theorem 1.1. Raz proved it for a constant-gap version of the problem, of which the exact promise is a restriction.
-- source:
--   R. Raz, Exponential Separation of Quantum and Classical Communication Complexity, STOC 1999, https://doi.org/10.1145/301250.301343, Theorem 3.8; cited for the upper half of Theorem 1.1 in C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 1.1, p. 1 and Section 3.4, p. 11

import Mathlib
import Definitions.hex_aa.hex_b7.Def_VSPSqrt_VSP

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem raz_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Even n → 2 ≤ n → (R13 n : ℝ) ≤ C * Real.sqrt n := by sorry
end VSPSqrt
