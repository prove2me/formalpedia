-- Prove2me | Theorems.hex_f8.hex_cf.Thm_PriorAgnosticAgg_RegGen_arith_exp6_sandwich
-- name    : PriorAgnosticAgg.RegGen_arith_exp6_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:57:38.252907+00:00
-- url     : https://prove2.me/theorems/f8cfdd94-6dc4-5b7c-9d25-23714584eed7
-- title:
--   Aggregators between $A$ and the exponential mean $M_6$ are general-minimax
-- statement:
--   **Aggregators between the arithmetic mean and the exponential mean $M_6$ are general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures with unknown state values (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For $k\neq0$ let
--   $$M_k(x_1,x_2)=\frac1k\log\frac{e^{kx_1}+e^{kx_2}}2$$
--   be the exponential (quasi-arithmetic) mean with generator $e^{kx}$. Suppose $f$ is Borel measurable and, for all $x_1,x_2\in[0,1]$,
--   $$\frac{x_1+x_2}2\ \le\ f(x_1,x_2)\ \le\ M_6(x_1,x_2).$$
--   Then
--   $$R_{\mathrm{Gen}}(f)=\tfrac14 .$$
--
--   $M_k$ increases with $k$ and tends to the arithmetic mean as $k\to0$. So every exponential mean $M_k$ with $0<k\le6$ is a general-minimax aggregator, as is every measurable aggregator squeezed between $A$ and $M_6$. Numerically the constant $6$ is essentially sharp for this family: $R_{\mathrm{Gen}}(M_k)>\tfrac14$ already for $k=6.05$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_arith_exp6_sandwich (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      (x₁ + x₂) / 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ Real.log ((Real.exp (6 * x₁) + Real.exp (6 * x₂)) / 2) / 6) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
