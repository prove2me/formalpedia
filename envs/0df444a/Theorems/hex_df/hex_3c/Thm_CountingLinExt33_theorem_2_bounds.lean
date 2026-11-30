-- Prove2me | Theorems.hex_df.hex_3c.Thm_CountingLinExt33_theorem_2_bounds
-- name    : CountingLinExt33.theorem_2_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:21:41.018129+00:00
-- url     : https://prove2.me/theorems/df3c10a4-e893-4c90-be68-5b99657b6a4a
-- title:
--   Proof of Theorem 2 — both cases are below $1.89^n$ ($\alpha=0.198$)
-- statement:
--   Let $\alpha=0.198$ and $x=\frac{\alpha}{2(1-\alpha)}=\frac{99}{802}$, so that $1+2x=\frac{500}{401}$.
--
--   1. $2(3/4)^{0.198}<1.8899$.
--   2. $(1+2x)\,x^{-\alpha}=\frac{500}{401}\bigl(\frac{802}{99}\bigr)^{0.198}<1.8899$.
--   3. If $k\ge\alpha n$, then $2^{n}(3/4)^{k}\le\bigl[2(3/4)^{\alpha}\bigr]^{n}$.
--   4. If $k<\alpha n$, then $2^{k}\binom nk\le\bigl[(1+2x)\,x^{-\alpha}\bigr]^{n}$.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), proof of Theorem 2, pp. 6–7

import Mathlib

namespace CountingLinExt33

theorem theorem_2_bounds :
    2 * (3 / 4 : ℝ) ^ (0.198 : ℝ) < 1.8899 ∧
    (500 / 401 : ℝ) * (802 / 99 : ℝ) ^ (0.198 : ℝ) < 1.8899 ∧
    (∀ n k : ℕ, (0.198 : ℝ) * n ≤ k →
      (2 : ℝ) ^ n * (3 / 4 : ℝ) ^ k ≤ (2 * (3 / 4 : ℝ) ^ (0.198 : ℝ)) ^ n) ∧
    (∀ n k : ℕ, (k : ℝ) < 0.198 * n →
      (2 : ℝ) ^ k * (Nat.choose n k : ℝ) ≤
        ((500 / 401 : ℝ) * (802 / 99 : ℝ) ^ (0.198 : ℝ)) ^ n) := by sorry

end CountingLinExt33
