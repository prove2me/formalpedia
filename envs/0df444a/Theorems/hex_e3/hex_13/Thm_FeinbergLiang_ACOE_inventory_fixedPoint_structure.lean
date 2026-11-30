-- Prove2me | Theorems.hex_e3.hex_13.Thm_FeinbergLiang_ACOE_inventory_fixedPoint_structure
-- name    : FeinbergLiang.ACOE.inventory_fixedPoint_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:46.900056+00:00
-- url     : https://prove2.me/theorems/e3131261-bb32-5e65-b9eb-85d80468411c
-- title:
--   Structure of the discounted fixed point: (s,S) form and continuity
-- statement:
--   Fix $\beta\in[0,1)$ with $\beta>\alpha^*$. Throughout, $L(y)=\mathbb E[h(y-D)]$ and the inventory cost is $c(x,a)=K\,\mathbb 1_{\{a>0\}}+\bar c a+L(x+a)$; the transition law $q(\cdot\mid x,a)$ is the law of $x+a-D$. Let $V:\mathbb R\to[0,\infty)$ be measurable, lower semicontinuous, $K$-convex and satisfy $V(x)=\min_{a\ge0}[c(x,a)+\beta\mathbb E V(x+a-D)]$ with the minimum attained. Then $V$ is continuous and there are $s\le S$ such that the $(s,S)$ policy $\phi$ (order up to $S$ iff $x<s$) attains the minimum everywhere:
--
--   $$V(x)=c(x,\phi(x))+\beta\,\mathbb E\,V(x+\phi(x)-D)\quad\text{for all }x.$$
--
--   This is the analytic content of Theorem 4.3 (Feinberg–Liang 2017a, Theorem 4.4(i), Theorem 5.3).
-- source:
--   Feinberg–Liang 2022, Theorem 4.3, p. 577; Feinberg–Liang 2017a Thm 4.4(i), Thm 5.3 (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem inventory_fixedPoint_structure (D : InventoryData) (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hβs : alphaStar D < (β : EReal)) (V : ℝ → ℝ≥0∞) (hVm : Measurable V)
    (hVl : LowerSemicontinuous V) (hVf : ∀ x, V x ≠ ⊤) (hVK : KConvex D.K (fun x => (V x).toReal))
    (hle : ∀ x (a : ℝ≥0), V x ≤ (inventoryMDP D).cost x a +
        ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, a)))
    (heq : ∀ x, ∃ a : ℝ≥0, V x = (inventoryMDP D).cost x a +
        ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, a))) :
    Continuous (fun x => (V x).toReal) ∧
    ∃ s S : ℝ, s ≤ S ∧ ∀ x, V x = (inventoryMDP D).cost x (sSPolicy s S x) +
      ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, sSPolicy s S x)) := by sorry

end FeinbergLiang.ACOE
