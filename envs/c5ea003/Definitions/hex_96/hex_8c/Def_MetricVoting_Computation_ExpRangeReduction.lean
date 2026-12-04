-- Prove2me | Definitions.hex_96.hex_8c.Def_MetricVoting_Computation_ExpRangeReduction
-- name    : MetricVoting_Computation_ExpRangeReduction
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:24.518725+00:00
-- url     : https://prove2.me/theorems/968c1697-eebb-56dc-b7ca-1ac456ea8bf6
-- title:
--   Certified exponential range reduction
-- statement:
--   The base Taylor interval is certified on `|x| ≤ 1`.  This file reduces an
--   arbitrary rational exponent by a positive integer scale, raises the resulting
--   rational upper endpoint to that scale, and proves both correctness and an
--   explicit propagated error bound.

import Definitions.hex_06.hex_d9.Def_MetricVoting_Computation_ExpLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Certified exponential range reduction

The base Taylor interval is certified on `|x| ≤ 1`.  This file reduces an
arbitrary rational exponent by a positive integer scale, raises the resulting
rational upper endpoint to that scale, and proves both correctness and an
explicit propagated error bound.
-/

set_option autoImplicit false

namespace MetricVoting.Computation

open Filter Topology

noncomputable section

/-- A positive integer strictly larger than `|x|`.  The witness is selected
from the Archimedean property; all subsequent interval operations are finite
rational computations. -/
def expRangeScale (x : ℚ) : ℕ :=
  Nat.find (exists_nat_gt |x|)

theorem abs_lt_expRangeScale (x : ℚ) :
    |x| < (expRangeScale x : ℚ) :=
  Nat.find_spec (exists_nat_gt |x|)

theorem expRangeScale_pos (x : ℚ) : 0 < expRangeScale x := by
  have habs : (0 : ℚ) ≤ |x| := abs_nonneg x
  have h := abs_lt_expRangeScale x
  exact_mod_cast lt_of_le_of_lt habs h

/-- Rational exponent after range reduction. -/
def expReducedArgument (x : ℚ) : ℚ :=
  x / expRangeScale x

theorem abs_expReducedArgument_le_one (x : ℚ) :
    |expReducedArgument x| ≤ 1 := by
  have hs : (0 : ℚ) < expRangeScale x := by
    exact_mod_cast expRangeScale_pos x
  rw [expReducedArgument, abs_div, abs_of_pos hs, div_le_one hs]
  exact (abs_lt_expRangeScale x).le

/-- Upper rational approximation for `exp x`, obtained by raising the upper
endpoint of the reduced Taylor interval. -/
def expScaledUpperApprox (x : ℚ) (p : ℕ) : ℚ :=
  (expInterval (expReducedArgument x) (expPrecisionOrder p)).upper ^
    expRangeScale x

theorem exp_eq_reduced_pow (x : ℚ) :
    Real.exp (x : ℝ) =
      Real.exp (expReducedArgument x : ℝ) ^ expRangeScale x := by
  rw [← Real.exp_nat_mul]
  congr 1
  have hs : (expRangeScale x : ℝ) ≠ 0 := by
    exact_mod_cast (expRangeScale_pos x).ne'
  unfold expReducedArgument
  push_cast
  field_simp

private theorem reduced_upper_mem (x : ℚ) (p : ℕ) :
    Real.exp (expReducedArgument x : ℝ) ≤
      (((expInterval (expReducedArgument x)
        (expPrecisionOrder p)).upper : ℚ) : ℝ) :=
  (exp_mem_interval (expReducedArgument x) (expPrecisionOrder p)
    (abs_expReducedArgument_le_one x)
    (by simp [expPrecisionOrder])).2

private theorem reduced_upper_pos (x : ℚ) (p : ℕ) :
    0 < (((expInterval (expReducedArgument x)
      (expPrecisionOrder p)).upper : ℚ) : ℝ) :=
  (Real.exp_pos _).trans_le (reduced_upper_mem x p)

theorem expScaledUpperApprox_pos (x : ℚ) (p : ℕ) :
    0 < expScaledUpperApprox x p := by
  have hreal : (0 : ℝ) < (expScaledUpperApprox x p : ℚ) := by
    rw [expScaledUpperApprox]
    push_cast
    exact pow_pos (reduced_upper_pos x p) _
  exact_mod_cast hreal

theorem exp_le_expScaledUpperApprox (x : ℚ) (p : ℕ) :
    Real.exp (x : ℝ) ≤ ((expScaledUpperApprox x p : ℚ) : ℝ) := by
  rw [exp_eq_reduced_pow, expScaledUpperApprox]
  push_cast
  exact pow_le_pow_left₀ (Real.exp_nonneg _) (reduced_upper_mem x p) _

private theorem reduced_upper_sub_exp_le (x : ℚ) (p : ℕ) :
    (((expInterval (expReducedArgument x)
        (expPrecisionOrder p)).upper : ℚ) : ℝ) -
        Real.exp (expReducedArgument x : ℝ) ≤
      1 / (2 : ℝ) ^ p := by
  let I := expInterval (expReducedArgument x) (expPrecisionOrder p)
  have hmem := exp_mem_interval (expReducedArgument x)
    (expPrecisionOrder p) (abs_expReducedArgument_le_one x)
      (by simp [expPrecisionOrder])
  have hwidth : ((I.width : ℚ) : ℝ) =
      (I.upper : ℝ) - (I.lower : ℝ) := by
    simp [RatInterval.width]
  have hdiff : (I.upper : ℝ) -
      Real.exp (expReducedArgument x : ℝ) ≤ (I.width : ℝ) := by
    rw [hwidth]
    linarith [hmem.1]
  have hpRat := expInterval_precision
    (expReducedArgument x) p (abs_expReducedArgument_le_one x)
  have hpReal :
      ((((expInterval (expReducedArgument x)
        (expPrecisionOrder p)).width : ℚ) : ℝ)) ≤
        (((1 / (2 : ℚ) ^ p : ℚ)) : ℝ) := by
    exact_mod_cast hpRat
  exact hdiff.trans (by simpa [I] using hpReal)

/-- Propagated error bound for arbitrary rational exponents. -/
theorem expScaledUpperApprox_error (x : ℚ) (p : ℕ) :
    |((expScaledUpperApprox x p : ℚ) : ℝ) - Real.exp (x : ℝ)| ≤
      (1 / (2 : ℝ) ^ p) * expRangeScale x *
        4 ^ (expRangeScale x - 1) := by
  let a : ℝ := (((expInterval (expReducedArgument x)
    (expPrecisionOrder p)).upper : ℚ) : ℝ)
  let b : ℝ := Real.exp (expReducedArgument x : ℝ)
  let s : ℕ := expRangeScale x
  have hbpos : 0 < b := Real.exp_pos _
  have hab : b ≤ a := reduced_upper_mem x p
  have hapos : 0 < a := hbpos.trans_le hab
  have hy_le : (expReducedArgument x : ℝ) ≤ 1 := by
    have h := (abs_le.mp (show |(expReducedArgument x : ℝ)| ≤ 1 by
      exact_mod_cast abs_expReducedArgument_le_one x)).2
    exact h
  have hb_three : b ≤ 3 := by
    exact (Real.exp_le_exp.mpr hy_le).trans Real.exp_one_lt_three.le
  have ha_sub_b : |a - b| ≤ 1 / (2 : ℝ) ^ p := by
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact reduced_upper_sub_exp_le x p
  have hmax : max |a| |b| ≤ 4 := by
    rw [abs_of_pos hapos, abs_of_pos hbpos, max_eq_left hab]
    have hprecision : 1 / (2 : ℝ) ^ p ≤ 1 := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
      simpa using one_div_le_one_div_of_le (by norm_num) hpow
    linarith [reduced_upper_sub_exp_le x p, hb_three]
  rw [expScaledUpperApprox, exp_eq_reduced_pow]
  push_cast
  change |a ^ s - b ^ s| ≤ _
  calc
    |a ^ s - b ^ s| ≤ |a - b| * s * max |a| |b| ^ (s - 1) :=
      abs_pow_sub_pow_le a b s
    _ ≤ (1 / (2 : ℝ) ^ p) * s * 4 ^ (s - 1) := by
      gcongr

/-- The range-reduced rational upper approximations attain every positive
real accuracy. -/
theorem exists_expScaledUpperApprox_precision (x : ℚ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℕ,
      |((expScaledUpperApprox x p : ℚ) : ℝ) - Real.exp (x : ℝ)| < ε := by
  let A : ℝ := expRangeScale x * 4 ^ (expRangeScale x - 1)
  have htend : Tendsto (fun p : ℕ => A * (1 / 2 : ℝ) ^ p) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  have hevent := (tendsto_order.1 htend).2 ε hε
  obtain ⟨p, hp⟩ := hevent.exists
  refine ⟨p, (expScaledUpperApprox_error x p).trans_lt ?_⟩
  simpa [A, one_div, inv_pow, mul_assoc, mul_comm, mul_left_comm] using hp

end

end MetricVoting.Computation


