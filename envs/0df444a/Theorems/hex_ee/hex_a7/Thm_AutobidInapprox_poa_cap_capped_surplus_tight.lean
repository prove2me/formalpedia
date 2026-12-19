-- Prove2me | Theorems.hex_ee.hex_a7.Thm_AutobidInapprox_poa_cap_capped_surplus_tight
-- name    : AutobidInapprox.poa_cap_capped_surplus_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:16:58.624263+00:00
-- url     : https://prove2.me/theorems/eea7f8b9-bc65-5441-921f-a77235e18817
-- title:
--   $M\cdot\mathrm{OPT}+(M-1)\sum_{m_i=M}\mathrm{sur}_i\le(2M-1)\mathrm{Wel}$ is tight
-- statement:
--   This result shows that the capped-surplus refinement of the cap-dependent price-of-anarchy bound is tight for every cap.
--
--   That refinement states: in an autobidding equilibrium $(m,x)$ of a no-reserve instance with cap $M$ and nonnegative values,
--
--   $$
--   M\cdot\mathrm{OPT}+(M-1)\sum_{i:\,m_i=M}\mathrm{sur}_i\le(2M-1)\,\mathrm{Wel}(x),\qquad\mathrm{sur}_i=\sum_jx_{ij}(v_{ij}-p_{ij}).
--   $$
--
--   **Claim.** For every $M\ge1$ there is a valid instance with two autobidders and two items, no reserves and cap $M$, together with an autobidding equilibrium $(m,x)$, such that:
--
--   1. $\mathrm{Wel}(x)=1$ and $\mathrm{OPT}=2-\tfrac1M$;
--   2. the autobidders at the cap keep zero surplus: $\sum_{m_i=M}\mathrm{sur}_i=0$;
--   3. consequently $M\cdot\mathrm{OPT}+(M-1)\sum_{m_i=M}\mathrm{sur}_i=(2M-1)\,\mathrm{Wel}(x)$.
--
--   In the witness, autobidder 1 has values $(1/M,1-1/M)$ and multiplier $M$, and wins both items at total price $1$, equal to its value. Autobidder 2 has values $(1,0)$ and wins nothing.
--
--   **Formalization Note** The instance is over `Fin 2`, and the capped set is encoded by `if m i = I.M`.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The capped-surplus form of the `2 - 1/M` bound is tight** (Definition 2.1, p. 8, and
Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1). For every cap
`M ≥ 1` there is a valid no-reserve instance with two autobidders and two items and an autobidding
equilibrium with welfare `1`, optimal welfare `2 - 1/M`, and zero surplus for the autobidders at the
cap, so that
`M · OPT + (M - 1) Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - p_{ij}) = (2M - 1) Wel(x)`. -/
theorem poa_cap_capped_surplus_tight (M : ℝ) (hM1 : 1 ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧
      I.welfare x = 1 ∧ I.optAllocWelfare = 2 - 1 / M ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 0 ∧
      I.M * I.optAllocWelfare +
        (I.M - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) =
        (2 * I.M - 1) * I.welfare x := by
  sorry

end AutobidInapprox
