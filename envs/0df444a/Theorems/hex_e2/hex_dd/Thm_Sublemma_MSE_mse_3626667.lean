-- Prove2me | Theorems.hex_e2.hex_dd.Thm_Sublemma_MSE_mse_3626667
-- name    : Sublemma.MSE.mse_3626667
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:18:42.389479+00:00
-- url     : https://prove2.me/theorems/e2dd2720-37af-5bb8-a321-45e6ba8156bc
-- title:
--   Excluding exponent one in a divisor-sum identity
-- statement:
--   Suppose $q$ is prime, $q<n$, $i\sigma(q^k)=2n^2$ and $i\mid\sigma(q^k)$ for natural numbers $i,k,n$, where $\sigma$ sums the divisors. Show that $k\ne1$.
-- source:
--   https://math.stackexchange.com/questions/3626667

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.MSE
theorem mse_3626667 : ∀ (q k n i : ℕ) (hq : q.Prime) (hqn : q < n) (hprod : i*ArithmeticFunction.sigma 1 (q^k)=2*n^2) (hdiv : i ∣ ArithmeticFunction.sigma 1 (q^k)), k ≠ 1 := by sorry
end Sublemma.MSE
