-- Prove2me | Theorems.hex_e1.hex_a8.Thm_ChoresWMMS_multiscale_fractional_bound
-- name    : ChoresWMMS.multiscale_fractional_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:57:16.00056+00:00
-- url     : https://prove2.me/theorems/e1a83da9-9702-5e98-ace8-8ede5f401012
-- title:
--   Theorem 4.8: the eligible assignment LP is feasible with budget $\beta(\rho,r)w_i$
-- statement:
--   Theorem 4.8 (multiscale fractional bound): the eligible assignment LP is feasible with budget $\beta(\rho,r)$.
--
--   Let $N$ be a finite nonempty set of agents with weights $w_i>0$, $M$ a finite set of chores, and $c_i(h)\ge0$ normalized costs satisfying the **packing promise** (2): for each agent $i$ there is an integral assignment $(B^i_j)_{j\in N}$ of all chores with
--   $$
--   c_i(B^i_j)\le w_j\qquad(j\in N).
--   $$
--   Fix $1<\rho<r$ and set
--   $$
--   \beta(\rho,r)=\frac{1+\ln(r/\rho)}{\dfrac{1+\ln\rho}{\rho}-\dfrac1r}.
--   $$
--   Then there is a fractional assignment $x=(x_{ih})$ with
--
--   1. $x_{ih}\ge0$, and $x_{ih}=0$ unless the pair is eligible, $c_i(h)\le\rho\,w_i$;
--   2. every chore is covered exactly once: $\sum_i x_{ih}=1$;
--   3. every agent's fractional load is within budget: $\sum_h c_i(h)\,x_{ih}\le\beta(\rho,r)\,w_i$.
--
--   This is the fractional half of the source's universal $\alpha(\rho,r)=\rho+\beta(\rho,r)$ upper bound. Rounding (Lemma 4.9) adds at most one eligible chore per agent, that is, at most $\rho w_i$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Theorem 4.8 (Multiscale fractional bound), p. 9, eq. (16), with the LP of Section 4.1 (eligible edges E_ρ, p. 5) and the packing promise eq. (2) of Lemma 3.3 (p. 4).

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem multiscale_fractional_bound {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (ρ r : ℝ) (hρ : 1 < ρ) (hρr : ρ < r) :
    ∃ x : N → M → ℝ, (∀ i h, 0 ≤ x i h) ∧ (∀ i h, ρ * w i < c i h → x i h = 0) ∧
      (∀ h, ∑ i, x i h = 1) ∧
      ∀ i, ∑ h, c i h * x i h ≤ (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) * w i := by sorry

end ChoresWMMS
