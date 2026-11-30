-- Prove2me | Theorems.hex_ea.hex_b7.Thm_FeinbergLiang_ACOE_avgCost_stationary_le_of_super
-- name    : FeinbergLiang.ACOE.avgCost_stationary_le_of_super
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:53.431242+00:00
-- url     : https://prove2.me/theorems/eab75ac9-9131-57ca-84f9-e2729c27880b
-- title:
--   Supersolution bound for the average cost of a stationary policy
-- statement:
--   Let $M$ be an MDP with nonnegative measurable cost $c$ and kernel $q$, let $\phi$ be a measurable stationary policy, $w\in[0,\infty]$, and let $f:X\to[0,\infty]$ be measurable with
--
--   $$c(x,\phi(x))+\int_X f(y)\,q(dy\mid x,\phi(x))\le w+f(x)\quad\text{for all }x.$$
--
--   Then for every $x$ with $f(x)<\infty$ the average cost of $\phi$ satisfies $w^\phi(x)=\limsup_{N}\frac1N\mathbb E^\phi_x\sum_{t<N}c(x_t,a_t)\le w$.
--
--   This is the step 'the left equation in (3.3) implies (3.1) and average-cost optimality' of Feinberg–Liang 2022, Theorem 3.2(ii).
-- source:
--   Feinberg–Liang 2022, Theorem 3.2(ii), p. 574 (standard argument) (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem avgCost_stationary_le_of_super {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (φ : X → A) (hφ : Measurable φ)
    (f : X → ℝ≥0∞) (hf : Measurable f) (w : ℝ≥0∞)
    (hsup : ∀ x, M.cost x (φ x) + ∫⁻ y, f y ∂(M.q (x, φ x)) ≤ w + f x) (x : X) (hx : f x ≠ ⊤) :
    avgCost M (Policy.ofStationary φ hφ) x ≤ w := by sorry

end FeinbergLiang.ACOE
