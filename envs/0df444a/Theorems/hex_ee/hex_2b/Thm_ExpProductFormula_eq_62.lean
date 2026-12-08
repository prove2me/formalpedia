-- Prove2me | Theorems.hex_ee.hex_2b.Thm_ExpProductFormula_eq_62
-- name    : ExpProductFormula.eq_62
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:08.74586+00:00
-- url     : https://prove2.me/theorems/ee2bdd01-f942-55bb-bca6-339f6878a2cd
-- title:
--   Eq. (62): the three-part S₂(x) = e^{(x/2)A}e^{(x/2)B}e^{xC}e^{(x/2)B}e^{(x/2)A} is a symmetric second-order approximant
-- statement:
--   For $A,B,C$ in a complete normed real algebra, $S_2(x)=e^{(x/2)A}e^{(x/2)B}e^{xC}e^{(x/2)B}e^{(x/2)A}=e^{x(A+B+C)}+O(x^3)$ as $x\to0$, and $S_2(x)S_2(-x)=I$ for every $x$.
--
--   Differences from the source:
--   - reading: arbitrary operators A, B ("with some commutation relation [A, B] ≠ 0") → arbitrary elements of any complete normed algebra over ℝ (matrices of any size, bounded operators on a Banach space); no commutation hypothesis; reason: standing assumption p. 1: exp must be a convergent power series, so the operators are bounded; [A, B] ≠ 0 only says the operators need not commute, and every claim also holds for commuting A, B
--   - encoding: remainder inside the exponent, e^{X(x) + O(x^k)} → product form e^{X(x)} + O(x^k), as Asymptotics.IsBigO at 𝓝 0 against x^k; reason: X(x) → X(0) and exp is a local diffeomorphism near X(0) with locally Lipschitz inverse, so both forms are equivalent
--   - reading: substituting (62) for (37) in the fractal decomposition → the symmetry S₂(x)S₂(−x) = I is stated as a clause; reason: the substitution uses that (62) is symmetric like (37)
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (62), p. 10

import Mathlib
import Definitions.hex_c0.hex_d6.Def_ExpProductFormula_Splitting

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology

namespace ExpProductFormula

/-- Eq. (62) (arXiv:math-ph/0506007v1, p. 10). For `A, B, C` in a complete normed real algebra,
the symmetric three-part product `S₂(x) = e^{(x/2)A} e^{(x/2)B} e^{xC} e^{(x/2)B} e^{(x/2)A}`
satisfies `S₂(x) = e^{x(A+B+C)} + O(x³)` as `x → 0`, and `S₂(x) S₂(−x) = I` for every `x`. -/
theorem eq_62 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B C : 𝔸) :
    ((fun x : ℝ => S2three A B C x - exp (x • (A + B + C))) =O[𝓝 0] fun x => x ^ 3) ∧
      ∀ x : ℝ, S2three A B C x * S2three A B C (-x) = 1 := by sorry

end ExpProductFormula
