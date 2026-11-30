-- Prove2me | solution 1 for CyclicTypeChannel.one_lt_Ipair_odd_order
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-08T22:31:00.946994+00:00
-- url     : https://prove2.me/submissions/d2f2cd2a-073f-45da-b11e-2ab2f406487a

-- Sol generated from Shared/CyclicTypeChannelOdd.lean
import Mathlib
import Definitions.hex_e2.hex_c0.Def_Shared_CyclicTypeChannel
import Definitions.hex_b3.hex_cc.Def_Shared_CyclicTypeChannelPrime
import Theorems.hex_13.hex_fc.Thm_CyclicTypeChannel_Ipair_lb_eleven
import Theorems.hex_5b.hex_80.Thm_CyclicTypeChannel_Ipair_lb_five
import Theorems.hex_16.hex_b0.Thm_CyclicTypeChannel_Ipair_lb_nineteen
import Theorems.hex_c6.hex_21.Thm_CyclicTypeChannel_Ipair_lb_seven
import Theorems.hex_8a.hex_d2.Thm_CyclicTypeChannel_Ipair_lb_seventeen
import Theorems.hex_23.hex_18.Thm_CyclicTypeChannel_Ipair_lb_thirteen
import Theorems.hex_0c.hex_eb.Thm_CyclicTypeChannel_Ipair_lb_thirtyone
import Theorems.hex_2c.hex_b5.Thm_CyclicTypeChannel_Ipair_lb_twentynine
import Theorems.hex_98.hex_a4.Thm_CyclicTypeChannel_Ipair_lb_twentythree
import Theorems.hex_b3.hex_4a.Thm_CyclicTypeChannel_Ipair_mul_of_coprime
import Theorems.hex_52.hex_d4.Thm_CyclicTypeChannel_Ipair_val_9
/-
# Odd cyclic orders above the one-bit cap

The exact-value files show the type-pair channel `Ipair n` breaking the one-bit
binary-fork cap at `n = 4, 6, 8, 10, 12, 16`, and staying below it at the odd
orders `3, 5, 9, 15` (`odd_orders_below_cap`).  That coincidence suggested that
the order-two element of the cyclic group is what pushes the channel above the
cap.  This file **refutes** that reading:

`one_lt_Ipair_odd_order` exhibits an explicit **odd** cyclic order

  `M = 9 · 5 · 7 · 11 · 13 · 17 · 19 · 23 · 29 · 31 = 300840735195`

with `1 < Ipair M`.  So the cap is broken by odd orders too; evenness is not the
mechanism.  What *is* the mechanism is CRT additivity (`Ipair_mul_of_coprime`)
together with the fact that every prime-order channel is strictly positive: the
channel of a squarefree-ish odd order is a *sum* of small positive prime
contributions.  The accumulation is *tight*: the prime-order values decay like
`Ipair p ≈ (log₂ p + 2/ln 2)/p²`, so the total over all odd prime powers
converges (numerically to `≈ 1.084`), and the ten primary parts used here
already give `1.0052…` — no odd order can exceed `1.09`, and only a long tail of
primes gets past `1` at all.

The proof is a chain of three ingredients, all already formal:

* `Ipair_prime` — the closed form for a prime cyclic order;
* `Ipair_val_9` — the exact value of the prime-power order `9`;
* `Ipair_mul_of_coprime` — CRT additivity.

Each prime contribution is bounded below by an explicit rational number obtained
from integer inequalities `2 ^ a ≤ x ^ 4096` and `x ^ 4096 ≤ 2 ^ c`
(`logb_ge_of_pow_le`, `logb_le_of_le_pow`); summing the ten bounds gives
`Ipair M ≥ 1.0052… > 1`.
-/

open CyclicTypeChannel

set_option exponentiation.threshold 100000

/-! ## 1. Rational bounds for binary logarithms -/

/-- If `2 ^ a ≤ x ^ b` then `a / b ≤ log₂ x`: a rational lower bound for a binary
logarithm, certified by an integer inequality. -/
lemma logb_ge_of_pow_le {x : ℝ} (hx : 0 < x) {a b : ℕ} (hb : 0 < b)
    (h : (2 : ℝ) ^ a ≤ x ^ b) : (a : ℝ) / (b : ℝ) ≤ Real.logb 2 x := by
  have h1 : Real.logb 2 ((2 : ℝ) ^ a) ≤ Real.logb 2 (x ^ b) :=
    (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).2 h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  nlinarith [h1]


/-! ## 2. Explicit rational lower bounds for the odd prime-order channels

Each bound is the closed form `Ipair_prime` evaluated with the two-sided
rational bounds of Section 1 at denominator `4096`. -/

/-- A rational lower bound for the prime-power value `Ipair 9 = -100/81 + (10/9) log₂ 3`. -/
lemma Ipair_lb_nine : (21835 / 41472 : ℝ) ≤ Ipair 9 := by
  have h3 : ((6492 : ℕ) : ℝ) / ((4096 : ℕ) : ℝ) ≤ Real.logb 2 3 :=
    logb_ge_of_pow_le (by norm_num) (by norm_num) (by norm_num)
  push_cast at h3
  rw [Ipair_val_9]
  linarith










/-! ## 3. An odd cyclic order above the one-bit cap -/





open CyclicTypeChannel in
theorem solution: 1 < Ipair 300840735195 := by
  have e45 : Ipair 45 = Ipair 9 + Ipair 5 := by
    rw [show (45 : ℕ) = 9 * 5 from by norm_num]
    exact Ipair_mul_of_coprime (by norm_num) (by norm_num) (by norm_num)
  have e315 : Ipair 315 = Ipair 45 + Ipair 7 := by
    rw [show (315 : ℕ) = 45 * 7 from by norm_num]
    exact Ipair_mul_of_coprime (by norm_num) (by norm_num) (by norm_num)
  have e3465 : Ipair 3465 = Ipair 315 + Ipair 11 := by
    rw [show (3465 : ℕ) = 315 * 11 from by norm_num]
    exact Ipair_mul_of_coprime (by norm_num) (by norm_num) (by norm_num)
  have e45045 : Ipair 45045 = Ipair 3465 + Ipair 13 := by
    rw [show (45045 : ℕ) = 3465 * 13 from by norm_num]
    exact Ipair_mul_of_coprime (by norm_num) (by norm_num) (by norm_num)
  have e765765 : Ipair 765765 = Ipair 45045 + Ipair 17 := by
    rw [show (765765 : ℕ) = 45045 * 17 from by norm_num]
    exact Ipair_mul_of_coprime (by norm_num) (by norm_num) (by norm_num)
  have e14549535 : Ipair 14549535 = Ipair 765765 + Ipair 19 := by
    rw [show (14549535 : ℕ) = 765765 * 19 from by norm_num]
    exact Ipair_mul_of_coprime (by norm_num) (by norm_num) (by norm_num)
  have e334639305 : Ipair 334639305 = Ipair 14549535 + Ipair 23 := by
    rw [show (334639305 : ℕ) = 14549535 * 23 from by norm_num]
    exact Ipair_mul_of_coprime (by norm_num) (by norm_num) (by norm_num)
  have e9704539845 : Ipair 9704539845 = Ipair 334639305 + Ipair 29 := by
    rw [show (9704539845 : ℕ) = 334639305 * 29 from by norm_num]
    exact Ipair_mul_of_coprime (by norm_num) (by norm_num) (by norm_num)
  have e300840735195 : Ipair 300840735195 = Ipair 9704539845 + Ipair 31 := by
    rw [show (300840735195 : ℕ) = 9704539845 * 31 from by norm_num]
    exact Ipair_mul_of_coprime (by norm_num) (by norm_num) (by norm_num)
  have b9 := Ipair_lb_nine
  have bfive := Ipair_lb_five
  have bseven := Ipair_lb_seven
  have beleven := Ipair_lb_eleven
  have bthirteen := Ipair_lb_thirteen
  have bseventeen := Ipair_lb_seventeen
  have bnineteen := Ipair_lb_nineteen
  have btwentythree := Ipair_lb_twentythree
  have btwentynine := Ipair_lb_twentynine
  have bthirtyone := Ipair_lb_thirtyone
  rw [e300840735195, e9704539845, e334639305, e14549535, e765765, e45045, e3465, e315, e45]
  linarith
