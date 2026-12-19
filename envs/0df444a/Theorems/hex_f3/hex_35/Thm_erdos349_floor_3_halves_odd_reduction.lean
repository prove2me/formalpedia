-- Prove2me | Theorems.hex_f3.hex_35.Thm_erdos349_floor_3_halves_odd_reduction
-- name    : erdos349_floor_3_halves_odd_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:17:38.513068+00:00
-- url     : https://prove2.me/theorems/f335ab8c-388c-5c84-a972-6fa28a3d99b2
-- title:
--   Interval imbalance reduction for odd floors of (3/2)^n
-- statement:
--   Given the uniform finite orbit estimate relating upper-half visits to middle-third visits plus odd-floor count, and arbitrarily long prefixes where upper-half visits beat middle-third visits by N/d, infinitely many n have odd floor((3/2)^n).

import Mathlib

open Finset

theorem erdos349_floor_3_halves_odd_reduction
    (bound : ∀ (x : ℝ) (N : ℕ),
      let a := fun n : ℕ => x * (3 / 2 : ℝ) ^ n
      let f := fun n => Int.fract (a n)
      (∑ n ∈ range N, if 1 / 2 ≤ f n then 1 else 0) ≤
        (∑ n ∈ range N, if 1 / 3 ≤ f n ∧ f n < 2 / 3 then 1 else 0) +
        ((range N).filter fun n => Odd ⌊a n⌋).card + 1)
    (gap : ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N > M,
      let f := fun n : ℕ => Int.fract ((3 / 2 : ℝ) ^ n)
      N + d * (∑ n ∈ range N, if 1 / 3 ≤ f n ∧ f n < 2 / 3 then 1 else 0) ≤
        d * (∑ n ∈ range N, if 1 / 2 ≤ f n then 1 else 0)) :
    {n : ℕ | Odd ⌊(3 / 2 : ℝ) ^ n⌋}.Infinite := by sorry
