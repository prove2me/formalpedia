-- Prove2me | Theorems.hex_f0.hex_b6.Thm_ExpProductFormula_eq_37_38
-- name    : ExpProductFormula.eq_37_38
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:41.926199+00:00
-- url     : https://prove2.me/theorems/f0b680b1-9085-59f0-9ed6-29e1ca70a6a6
-- title:
--   Eqs. (37)–(38): S₂(x)S₂(−x) = I, the exponent of S₂ has only odd orders, and S₂ is a second-order approximant
-- statement:
--   For $A,B$ in a complete normed real algebra and $S_2(x)=e^{(x/2)A}e^{xB}e^{(x/2)A}$: (a) $S_2(x)S_2(-x)=I$ for all $x$ (38); (b) there are $R_3,R_5,\dots$ with $R_3=-\tfrac1{24}[A,[A,B]]+\tfrac1{12}[B,[B,A]]$ and $\varepsilon>0$ such that for $|x|<\varepsilon$ the series $\sum_jx^{2j+3}R_{2j+3}$ converges and $S_2(x)=e^{x(A+B)+x^3R_3+x^5R_5+\cdots}$ (37); (c) $S_2(x)=e^{x(A+B)}+O(x^3)$.
--
--   Differences from the source:
--   - reading: arbitrary operators A, B ("with some commutation relation [A, B] ≠ 0") → arbitrary elements of any complete normed algebra over ℝ (matrices of any size, bounded operators on a Banach space); no commutation hypothesis; reason: standing assumption p. 1: exp must be a convergent power series, so the operators are bounded; [A, B] ≠ 0 only says the operators need not commute, and every claim also holds for commuting A, B
--   - encoding: R₃ named but not displayed → R₃ = −(1/24)[A,[A,B]] + (1/12)[B,[B,A]]; reason: the value of the paper's R₃ (standard; checked numerically at planning); the existential statement fixes R 0 to it
--   - reading: S₂(x) = e^{x(A+B)+x³R₃+x⁵R₅+⋯} with no range of x → for |x| < ε (some ε > 0); reason: the exponent series is a convergent expansion only near x = 0
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (37)–(38), p. 7

import Mathlib
import Definitions.hex_c0.hex_d6.Def_ExpProductFormula_Splitting

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology

namespace ExpProductFormula

/-- Eqs. (37)–(38) (arXiv:math-ph/0506007v1, p. 7). For `A, B` in a complete normed real algebra
and `S₂(x) = e^{(x/2)A} e^{xB} e^{(x/2)A}`:
(a) `S₂(x) S₂(−x) = I` for every real `x` (Eq. (38));
(b) the exponent of `S₂` has only odd orders: there are `R₃, R₅, … ∈ 𝔸` (`R j` is `R_{2j+3}`)
and `ε > 0` such that for `|x| < ε` the series `∑ⱼ x^{2j+3} R_{2j+3}` converges and
`S₂(x) = e^{x(A+B) + x³R₃ + x⁵R₅ + ⋯}` (Eq. (37)), with `R₃ = −(1/24)[A,[A,B]] + (1/12)[B,[B,A]]`;
(c) `S₂` is a second-order approximant: `S₂(x) = e^{x(A+B)} + O(x³)`. -/
theorem eq_37_38 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    (∀ x : ℝ, S2 A B x * S2 A B (-x) = 1) ∧
      (∃ R : ℕ → 𝔸, R 0 = R3 A B ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, |x| < ε →
        Summable (fun j : ℕ => x ^ (2 * j + 3) • R j) ∧
          S2 A B x = exp (x • (A + B) + ∑' j : ℕ, x ^ (2 * j + 3) • R j)) ∧
      ((fun x : ℝ => S2 A B x - exp (x • (A + B))) =O[𝓝 0] fun x => x ^ 3) := by sorry

end ExpProductFormula
