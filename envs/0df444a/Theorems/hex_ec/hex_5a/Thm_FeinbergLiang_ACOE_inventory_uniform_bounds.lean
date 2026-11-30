-- Prove2me | Theorems.hex_ec.hex_5a.Thm_FeinbergLiang_ACOE_inventory_uniform_bounds
-- name    : FeinbergLiang.ACOE.inventory_uniform_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:50.028218+00:00
-- url     : https://prove2.me/theorems/ec5af8bc-f984-58d9-83b2-254bb118777f
-- title:
--   Uniform bounds on discounted relative values and thresholds
-- statement:
--   Let $\alpha_0\in[0,1)$ with $\alpha_0>\alpha^*$. There are $b\ge0$ and measurable finite functions $U,\bar U:\mathbb R\to[0,\infty)$ with $\mathbb E\,\bar U(x-D)<\infty$ for all $x$ and $U(z)\le\bar U(w)$ whenever $|z-w|\le1$, such that:
--
--   1. $u_\beta(x)\le U(x)$ for all $\beta\in[\alpha_0,1)$ and $x$;
--   2. $(1-\beta)m_\beta\le b$ for all $\beta\in[0,1)$;
--   3. every discount-optimal $(s,S)$ policy with $s\le S$ for $\beta\in[\alpha_0,1)$ has $-b\le s$ and $S\le b$.
--
--   These are the uniform estimates of Lemma 4.6 and of the boundedness part of Theorem 4.4, with a dominating function constructed directly from the optimality equation.
-- source:
--   Feinberg–Liang 2022, Lemma 4.6, (4.11)–(4.13), Theorem 4.4, pp. 578–579 (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem inventory_uniform_bounds (D : InventoryData) (α0 : ℝ) (hα0 : α0 ∈ Set.Ico (0 : ℝ) 1)
    (hα0s : alphaStar D < (α0 : EReal)) :
    ∃ (b : ℝ) (U Ub : ℝ → ℝ≥0∞), 0 ≤ b ∧ Measurable U ∧ Measurable Ub ∧
      (∀ x, U x ≠ ⊤) ∧ (∀ x, Ub x ≠ ⊤) ∧ (∀ x, ∫⁻ d, Ub (x - d) ∂D.μ ≠ ⊤) ∧
      (∀ z w : ℝ, |z - w| ≤ 1 → U z ≤ Ub w) ∧
      (∀ β ∈ Set.Ico α0 1, ∀ x, uRel (inventoryMDP D) β x ≤ U x) ∧
      (∀ β ∈ Set.Ico (0 : ℝ) 1,
        ENNReal.ofReal (1 - β) * mDisc (inventoryMDP D) β ≤ ENNReal.ofReal b) ∧
      (∀ β ∈ Set.Ico α0 1, ∀ s S : ℝ, s ≤ S →
        IsDiscOptimal (inventoryMDP D)
          (Policy.ofStationary (sSPolicy s S) (measurable_sSPolicy s S)) β →
        -b ≤ s ∧ S ≤ b) := by sorry

end FeinbergLiang.ACOE
