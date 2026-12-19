-- Prove2me | Theorems.hex_fe.hex_09.Thm_PriorAgnosticAgg_RegGen_six_point_test
-- name    : PriorAgnosticAgg.RegGen_six_point_test
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:26:11.720275+00:00
-- url     : https://prove2.me/theorems/fe09de11-5009-5474-9764-3b18f4152c7d
-- title:
--   Six-point lower bound on worst-case regret
-- statement:
--   **A six-point lower bound on the worst-case regret of any aggregator.** Let $f:\mathbb R^2\to\mathbb R$ be any aggregation function. Write $R_{01}(f)$ for its worst-case expected squared regret over the information structures of Section 3 (binary state $\omega\in\{0,1\}$ revealed by the experts' joint information), and $R_{\mathrm{Gen}}(f)$ for the worst case over all binary-state information structures (Section 4.2). Then both $R_{01}(f)$ and $R_{\mathrm{Gen}}(f)$ are at least
--   $$\tfrac3{10}f(\tfrac14,\tfrac14)^2+\tfrac1{10}\bigl(f(\tfrac14,\tfrac12)-1\bigr)^2+\tfrac1{10}\bigl(f(\tfrac12,\tfrac14)-1\bigr)^2+\tfrac1{10}f(\tfrac12,\tfrac34)^2+\tfrac1{10}f(\tfrac34,\tfrac12)^2+\tfrac3{10}\bigl(f(\tfrac34,\tfrac34)-1\bigr)^2 .$$
--
--   The bound comes from one calibrated joint law of reports and state. It puts mass $0.3$ on $(x_1,x_2,\omega)=(\tfrac14,\tfrac14,0)$ and $(\tfrac34,\tfrac34,1)$, and mass $0.1$ on each of $(\tfrac14,\tfrac12,1)$, $(\tfrac12,\tfrac14,1)$, $(\tfrac12,\tfrac34,0)$, $(\tfrac34,\tfrac12,0)$. In this law each expert's report equals the conditional probability of $\omega=1$ given that report, and the two reports together determine $\omega$. It is an extremal point of the dual linear program for the regret of profiles of the average. It certifies that an aggregator has regret above the minimax value $\tfrac14$ even when the aggregator passes every diagonal test.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; Section 3 (two-expert model with binary state)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_six_point_test (f : ℝ → ℝ → ℝ) :
    ((3 / 10 * f (1 / 4) (1 / 4) ^ 2 + 1 / 10 * (f (1 / 4) (1 / 2) - 1) ^ 2
        + 1 / 10 * (f (1 / 2) (1 / 4) - 1) ^ 2 + 1 / 10 * f (1 / 2) (3 / 4) ^ 2
        + 1 / 10 * f (3 / 4) (1 / 2) ^ 2 + 3 / 10 * (f (3 / 4) (3 / 4) - 1) ^ 2 : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((3 / 10 * f (1 / 4) (1 / 4) ^ 2 + 1 / 10 * (f (1 / 4) (1 / 2) - 1) ^ 2
        + 1 / 10 * (f (1 / 2) (1 / 4) - 1) ^ 2 + 1 / 10 * f (1 / 2) (3 / 4) ^ 2
        + 1 / 10 * f (3 / 4) (1 / 2) ^ 2 + 3 / 10 * (f (3 / 4) (3 / 4) - 1) ^ 2 : ℝ) : EReal)
      ≤ RegGen.{u} f := by sorry
end PriorAgnosticAgg
