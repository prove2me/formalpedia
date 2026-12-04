-- Prove2me | Theorems.hex_fa.hex_f0.Thm_LefebvreLemmas_ineq_card_sq_le_sum_mul_sum_inv
-- name    : LefebvreLemmas.ineq_card_sq_le_sum_mul_sum_inv
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:51.553578+00:00
-- url     : https://prove2.me/theorems/faf0aa94-ebdb-5a40-8005-6819ebab9f9a
-- title:
--   Am hm
-- statement:
--   Let $s$ be a finite index set and $a_i > 0$ for $i \in s$. Then
--   $$|s|^2 \le \Big(\sum_{i \in s} a_i\Big)\Big(\sum_{i \in s} \frac{1}{a_i}\Big),$$
--   i.e. the harmonic mean is at most the arithmetic mean.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Arithmetic-harmonic mean inequality (consequence of the Cauchy-Schwarz inequality). Classical; folklore.

import Mathlib
set_option autoImplicit false
universe u

namespace LefebvreLemmas

theorem ineq_card_sq_le_sum_mul_sum_inv {ι : Type u} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 < a i) :
    (s.card : ℝ) ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, 1 / a i := by sorry

end LefebvreLemmas
