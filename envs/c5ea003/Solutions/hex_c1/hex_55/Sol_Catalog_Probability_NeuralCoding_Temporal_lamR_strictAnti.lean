-- Prove2me | solution 1 for Catalog.Probability.NeuralCoding.Temporal.lamR_strictAnti
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T01:34:57.918914+00:00
-- url     : https://prove2.me/submissions/6203e599-3f59-4ef4-810d-d1bf272eafd5

-- Sol generated from Probability/RefractoryGrowthRate.lean
import Mathlib
import Definitions.hex_fb.hex_c1.Def_Probability_RefractoryGeneralized
import Definitions.hex_66.hex_01.Def_Probability_RefractoryGrowthRate
import Theorems.hex_ec.hex_6b.Thm_Catalog_Probability_NeuralCoding_Temporal_charFn_strictMonoOn
/-
Copyright (c) 2025 Harmonic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The exact growth rate of refractory temporal codes

`RefractoryGeneralized.lean` proved the combinatorial half of the refractory
capacity problem: the number `c_r(n) = (trainsR r n).card` of admissible spike
trains in a window of `n` bins, for a neuron with an `r`-bin refractory period,
satisfies

`c_r(n) = n + 1` for `n ≤ r`,   `c_r(n + r + 1) = c_r(n + r) + c_r(n)`,

whose characteristic equation is `x ^ (r + 1) = x ^ r + 1`.  Only crude rate
bounds (`c_r((r+1)m) ≤ (2^r + 1)^m`) were available there.

This file settles the *analytic* half: the exponential growth rate of `c_r` is
exactly the root of the characteristic equation.

## Main definitions

* `lamR r` : the unique real `x ≥ 1` with `x ^ r * (x - 1) = 1`, equivalently
  `x ^ (r + 1) = x ^ r + 1`.  It lies in `(1, 2]`.

## Main results

* `lamR_unique` : uniqueness of the root, and `lamR_one_eq_goldenRatio`,
  `lamR_zero` : `λ_0 = 2`, `λ_1 = φ`.
* `card_trainsR_le_lamR`, `lamR_le_card_trainsR` : the two-sided bound
  `λ_r ^ n ≤ λ_r ^ r * c_r(n)` and `c_r(n) ≤ (r + 1) * λ_r ^ n`.
* `tendsto_log_card_trainsR` : `log c_r(n) / n → log λ_r`;
  `tendsto_card_trainsR_rpow` : `c_r(n) ^ (1/n) → λ_r`;
  `tendsto_temporal_rate` : the bit rate `log₂ c_r(n) / n → log₂ λ_r`.
* `lamR_strictAnti` : `λ_{r+1} < λ_r` — a longer refractory period strictly
  lowers the rate — and `tendsto_lamR_one` : `λ_r → 1`, so the rate tends to `0`.
* `lamR_two_bounds` : `1.46 < λ_2 < 1.47`, hence a rate of about `0.55` bits per
  bin, well below the `2/3` upper bound proved earlier.
-/

open Catalog.Probability.NeuralCoding.Temporal

open Filter Topology

/-! ## 1.  The characteristic root -/






theorem lamR_mem_Icc (r : ℕ) : lamR r ∈ Set.Icc (1 : ℝ) 2 :=
  (exists_charFn_eq_one r).choose_spec.1

theorem charFn_lamR (r : ℕ) : charFn r (lamR r) = 1 :=
  (exists_charFn_eq_one r).choose_spec.2

theorem lamR_spec (r : ℕ) : (lamR r) ^ r * (lamR r - 1) = 1 := charFn_lamR r

theorem one_lt_lamR (r : ℕ) : 1 < lamR r := by
  rcases lt_or_eq_of_le (lamR_mem_Icc r).1 with h | h
  · exact h
  · exfalso
    have := lamR_spec r
    rw [← h] at this
    norm_num at this







/-! ## 2.  Two-sided bounds on the capacity -/



/-! ## 3.  The growth rate -/






/-! ## 4.  Monotonicity in the refractory period -/




/-! ## 5.  Numerics for the two-bin refractory period -/




open Catalog.Probability.NeuralCoding.Temporal in
theorem solution(r : ℕ) : lamR (r + 1) < lamR r := by
  have hmono := charFn_strictMonoOn (r + 1)
  have hr1 : (1 : ℝ) ≤ lamR (r + 1) := (lamR_mem_Icc (r + 1)).1
  have hr : (1 : ℝ) ≤ lamR r := (lamR_mem_Icc r).1
  have hval : charFn (r + 1) (lamR r) = lamR r := by
    have := lamR_spec r
    simp only [charFn, pow_succ]
    calc (lamR r) ^ r * lamR r * (lamR r - 1)
        = lamR r * ((lamR r) ^ r * (lamR r - 1)) := by ring
      _ = lamR r * 1 := by rw [this]
      _ = lamR r := by ring
  have hlt : charFn (r + 1) (lamR (r + 1)) < charFn (r + 1) (lamR r) := by
    rw [charFn_lamR (r + 1), hval]
    exact one_lt_lamR r
  exact hmono.lt_iff_lt hr1 hr |>.mp hlt
