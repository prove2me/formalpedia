-- Prove2me | Theorems.hex_e7.hex_67.Thm_ConsumerMenuComplexity_Independent_lagrangian_structured_formula
-- name    : ConsumerMenuComplexity.Independent.lagrangian_structured_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:40:05.101678+00:00
-- url     : https://prove2.me/theorems/e767cbe7-a62d-564e-a788-431af2399c6d
-- title:
--   The modified Lagrangian of a structured menu (eq. (12))
-- statement:
--   Let $f$ be a probability density on $(0,\infty)$ satisfying (F1) and (F2), let $v_2\sim U(0,1)$, and let $c\in\mathbb R$. Let $M$ be an admissible mechanism that selects from a valid structured menu: only single-item lotteries, and the only option allocating item 2 is the free lottery $(0,d,0)$ with $0\le d\le1$. Write $u_1(v_1)=u^M(v_1,0)$. Then the function
--
--   $$g(v_1)=\big(f(v_1)+f'(v_1)\big)\,\mathbb E_{v_2}\big[(u_1(v_1)-d v_2)_+\big]+c\,f(v_1)\min\{d,u_1(v_1)\}$$
--
--   is integrable on $(0,\infty)$, and the modified Lagrangian $L_{1,c}(M)=U(M)-a_1(M)-c\,a_2(M)$ is the finite real number
--
--   $$L_{1,c}(M)=d\Big(\frac12-c\Big)+\int_0^\infty g(v_1)\,dv_1 .$$
--
--   This is equation (12) of the source. It reduces the objective of a structured menu to the one-dimensional curve $u_1$ and the free-lottery probability $d$; Lemmas B.1 and B.2 maximize it pointwise.
-- source:
--   Goldner–Mohan–Phung, On the Menu Complexity of Consumer Utility Maximization (STOC 2027 submission #10, Nov 3 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/10.pdf, §5.2, equation (12), PDF p.19 (printed p.18)

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped ENNReal NNReal

namespace ConsumerMenuComplexity.Independent

/-- Equation (12), PDF p.19: the modified Lagrangian of a structured menu with free item-2
lottery `(0,d,0)` and item-1 axis utility `u₁(v₁) = u(v₁,0)`. -/
theorem lagrangian_structured_formula (f : ℝ → ℝ) (hf : IsDensity f) (hF1 : F1 f) (hF2 : F2 f)
    (c d : ℝ) (S : Set Option) (M : Mechanism) (hS : ValidMenu S) (hM : Admissible M)
    (hchoice : Selects S M) (hstructured : Structured S d) :
    IntegrableOn (fun t : ℝ => (f t + deriv f t) *
        (∫ w in Set.Ioo (0:ℝ) 1, max (utility M (typeAt t.toNNReal 0) - d * w) 0) +
        c * f t * min d (utility M (typeAt t.toNNReal 0))) (Set.Ioi 0) ∧
    lagrangian (productLaw (densityLaw f) uniformLaw) ![1, c] M =
      ((d * (1 / 2 - c) + ∫ t in Set.Ioi (0:ℝ), ((f t + deriv f t) *
        (∫ w in Set.Ioo (0:ℝ) 1, max (utility M (typeAt t.toNNReal 0) - d * w) 0) +
        c * f t * min d (utility M (typeAt t.toNNReal 0))) : ℝ) : EReal) := by sorry

end ConsumerMenuComplexity.Independent
