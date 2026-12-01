-- Prove2me | Theorems.hex_e2.hex_b1.Thm_CollatzThreeCut_three_cut
-- name    : CollatzThreeCut.three_cut
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-30T14:42:30.621572+00:00
-- url     : https://prove2.me/theorems/e2b1944a-6bd7-5145-a4f1-1a84ef8c7882
-- title:
--   Three-cut prime-power cancellation for centered Collatz joins
-- statement:
--   Take two adjacent signed integer joins $2^{m_i}x_{i+1}-3^{n_i}x_i=35e_i$ with positive limbs and bridge factors coprime to six. Cross-weight the joins to cancel 35. The resulting integer is divisible by the product of the two minimum prime powers. At unequal corresponding clocks the indicated valuation is exact. If either clock differs, the result is nonzero and the two stated strict normalized size inequalities hold.
-- source:
--   https://github.com/xiangyazi24/collatz-frontier/blob/d15fa7a4cee1894d21b335a98c7b9431937603d7/research/dot/collatz-three-cut-lean-r1/ThreeCut.lean

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

theorem CollatzThreeCut.three_cut
    {x0 x1 x2 e0 e1 : ℤ} {m0 m1 n0 n1 : ℕ}
    (hx0 : 0 < x0) (hx1 : 0 < x1) (hx2 : 0 < x2)
    (he0 : 0 < e0) (he1 : 0 < e1)
    (cx0 : IsCoprime x0 6) (cx1 : IsCoprime x1 6) (cx2 : IsCoprime x2 6)
    (ce0 : IsCoprime e0 6) (ce1 : IsCoprime e1 6)
    (h0 : 2 ^ m0 * x1 - 3 ^ n0 * x0 = 35 * e0)
    (h1 : 2 ^ m1 * x2 - 3 ^ n1 * x1 = 35 * e1) :
    let R : ℤ := e1 * 3 ^ n0 * x0 - e0 * 3 ^ n1 * x1
    R = e1 * 2 ^ m0 * x1 - e0 * 2 ^ m1 * x2 ∧
      (2 ^ min m0 m1 * 3 ^ min n0 n1 ∣ R) ∧
      (m0 ≠ m1 → ¬ 2 ^ (min m0 m1 + 1) ∣ R) ∧
      (n0 ≠ n1 → ¬ 3 ^ (min n0 n1 + 1) ∣ R) ∧
      ((m0 ≠ m1 ∨ n0 ≠ n1) →
        R ≠ 0 ∧
          (2 : ℤ) ^ min m0 m1 < max e0 e1 * 3 ^ (max n0 n1 - min n0 n1) * max x0 x1 ∧
          (3 : ℤ) ^ min n0 n1 < max e0 e1 * 2 ^ (max m0 m1 - min m0 m1) * max x1 x2) := by sorry
