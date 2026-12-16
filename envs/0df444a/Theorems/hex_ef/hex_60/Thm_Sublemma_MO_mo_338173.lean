-- Prove2me | Theorems.hex_ef.hex_60.Thm_Sublemma_MO_mo_338173
-- name    : Sublemma.MO.mo_338173
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:13.578131+00:00
-- url     : https://prove2.me/theorems/ef60510b-c3e4-540d-ad4c-7730efb397fb
-- title:
--   Newton sums for three integers
-- statement:
--   For integers $x,y,z$ let $e_1,e_2,e_3$ be their elementary symmetric functions. Start the sequence with $e_1$, $e_1^2-2e_2$, $e_1^3-3e_1e_2+3e_3$ and set $p_{k+3}=e_1p_{k+2}-e_2p_{k+1}+e_3p_k$ for $k\ge1$. Then $p_n=x^n+y^n+z^n$ for every $n\ge1$.
-- source:
--   https://mathoverflow.net/questions/338173

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

def P (e1 e2 e3 : ℤ) : ℕ → ℤ
  | 0 => e1
  | 1 => e1 ^ 2 - 2 * e2
  | 2 => e1 ^ 3 - 3 * e1 * e2 + 3 * e3
  | k + 3 => e1 * P e1 e2 e3 (k + 2) - e2 * P e1 e2 e3 (k + 1) + e3 * P e1 e2 e3 k

namespace Sublemma.MO
theorem mo_338173 : ∀ x y z : ℤ, ∀ n : ℕ, 1 ≤ n →
    P (x + y + z) (x * y + x * z + y * z) (x * y * z) (n - 1) = x ^ n + y ^ n + z ^ n := by sorry
end Sublemma.MO
