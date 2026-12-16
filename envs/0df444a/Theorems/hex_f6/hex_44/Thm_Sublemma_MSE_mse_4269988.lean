-- Prove2me | Theorems.hex_f6.hex_44.Thm_Sublemma_MSE_mse_4269988
-- name    : Sublemma.MSE.mse_4269988
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:18:41.32682+00:00
-- url     : https://prove2.me/theorems/f6440289-4c8a-5d58-a13c-07d3319d9dd6
-- title:
--   Integer gaps between factors and a prime-power example
-- statement:
--   Prove that an integer strictly between $2^r$ and an integer $t$ forces their distance to be at least two. Exhibit a prime $p$ and natural $k,m,r,t$ with $p\equiv k\equiv1\pmod4$, $r\ge2$, $m,t$ odd, $\gcd(p,m)=1$, $m^2=p^k+2^rt$, $2^r<m<t$, $p^k<m$ and $t-2^r>2$.
-- source:
--   https://math.stackexchange.com/questions/4269988

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Algebra.Order.Ring.Abs

set_option autoImplicit false

namespace Sublemma.MSE
theorem mse_4269988 : (∀ m t : ℤ, ∀ r : ℕ,
      min (2^r) t < m → m < max (2^r) t → 2 ≤ |2^r-t|) ∧
    (∃ p k m r t : ℕ,
      p.Prime ∧ p % 4 = 1 ∧ k % 4 = 1 ∧
      2 ≤ r ∧ t % 2 = 1 ∧ m % 2 = 1 ∧ p.Coprime m ∧
      m^2 = p^k + 2^r*t ∧ 2^r < m ∧ m < t ∧ p^k < m ∧ 2 < t - 2^r) := by sorry
end Sublemma.MSE
