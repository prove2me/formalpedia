-- Prove2me | Definitions.hex_06.hex_d9.Def_MetricVoting_Computation_ExpLog
-- name    : MetricVoting_Computation_ExpLog
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:09.013966+00:00
-- url     : https://prove2.me/theorems/06d99ce8-f2a5-555c-806f-6d5471dba227
-- title:
--   Certified rational intervals for `exp` and `log`
-- statement:
--   All endpoints in this file are computed in `ℚ`.  The exponential interval is
--   based on the Taylor polynomial and the explicit remainder estimate already
--   proved in mathlib.  The logarithm interval uses the atanh series

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Certified rational intervals for `exp` and `log`

All endpoints in this file are computed in `ℚ`.  The exponential interval is
based on the Taylor polynomial and the explicit remainder estimate already
proved in mathlib.  The logarithm interval uses the atanh series

`log q = 2 * ∑ x^(2i+1)/(2i+1)`, where `x = (q-1)/(q+1)`.

The definitions are executable finite rational computations.  Their
correctness theorems only compare their rational endpoints, cast to `ℝ`, with
the analytic functions from mathlib.
-/

set_option autoImplicit false

namespace MetricVoting.Computation

open scoped BigOperators
open Finset
open Filter
open Topology

/-- A closed interval with exactly rational endpoints. -/
structure RatInterval where
  lower : ℚ
  upper : ℚ
deriving DecidableEq, Repr

namespace RatInterval

/-- Width of a rational interval. -/
def width (I : RatInterval) : ℚ := I.upper - I.lower

/-- A real number belongs to a rational interval after casting its endpoints. -/
def Contains (I : RatInterval) (x : ℝ) : Prop :=
  (I.lower : ℝ) ≤ x ∧ x ≤ (I.upper : ℝ)

end RatInterval

/-- The first `n` terms of the exponential series, computed in `ℚ`. -/
def expSeries (x : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range n, x ^ k / k.factorial

/-- Mathlib's explicit Taylor remainder bound, computed in `ℚ`. -/
def expRadius (x : ℚ) (n : ℕ) : ℚ :=
  |x| ^ n * ((n.succ : ℚ) / (n.factorial * n : ℚ))

/-- A certified rational interval for `exp x` when `|x| ≤ 1` and `n > 0`. -/
def expInterval (x : ℚ) (n : ℕ) : RatInterval where
  lower := expSeries x n - expRadius x n
  upper := expSeries x n + expRadius x n

lemma cast_expSeries (x : ℚ) (n : ℕ) :
    ((expSeries x n : ℚ) : ℝ) =
      ∑ k ∈ range n, (x : ℝ) ^ k / k.factorial := by
  simp [expSeries]

lemma cast_expRadius (x : ℚ) (n : ℕ) :
    ((expRadius x n : ℚ) : ℝ) =
      |(x : ℝ)| ^ n * ((n + 1 : ℝ) / (n.factorial * n : ℝ)) := by
  simp [expRadius, Nat.cast_succ]

/-- Correctness of the executable exponential interval on the unit interval. -/
theorem exp_mem_interval (x : ℚ) (n : ℕ) (hx : |x| ≤ 1) (hn : 0 < n) :
    (expInterval x n).Contains (Real.exp (x : ℝ)) := by
  have hxR : |(x : ℝ)| ≤ 1 := by exact_mod_cast hx
  have h := Real.exp_bound hxR hn
  rw [← cast_expSeries] at h
  have hr :
      ((expRadius x n : ℚ) : ℝ) =
        |(x : ℝ)| ^ n * (↑n.succ / (↑n.factorial * ↑n)) := by
    simp [expRadius]
  rw [← hr] at h
  rcases abs_sub_le_iff.mp h with ⟨hu, hl⟩
  constructor <;> simp only [RatInterval.Contains, expInterval,
    Rat.cast_sub, Rat.cast_add]
  · linarith
  · linarith

@[simp] theorem expInterval_width (x : ℚ) (n : ℕ) :
    (expInterval x n).width = 2 * expRadius x n := by
  simp [RatInterval.width, expInterval]
  ring

/-- A deliberately simple, executable precision schedule. -/
def expPrecisionOrder (p : ℕ) : ℕ := 2 ^ (p + 2)

lemma expRadius_le_two_div (x : ℚ) (n : ℕ) (hx : |x| ≤ 1) (hn : 0 < n) :
    expRadius x n ≤ 2 / n := by
  have habs : 0 ≤ |x| := abs_nonneg _
  have hpow : |x| ^ n ≤ 1 := pow_le_one₀ habs hx
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hfac : (n : ℚ) ≤ n.factorial := by
    exact_mod_cast Nat.self_le_factorial n
  have hden : (0 : ℚ) < (n.factorial : ℚ) * n := mul_pos (by positivity) hnQ
  have hnum : (n.succ : ℚ) ≤ 2 * n := by
    have : n.succ ≤ 2 * n := by omega
    exact_mod_cast this
  have hdenle : (n * n : ℚ) ≤ (n.factorial : ℚ) * n := by
    gcongr
  unfold expRadius
  calc
    |x| ^ n * ((n.succ : ℚ) / (n.factorial * n : ℚ))
        ≤ 1 * ((n.succ : ℚ) / (n.factorial * n : ℚ)) := by
          gcongr
    _ ≤ (n.succ : ℚ) / (n * n : ℚ) := by
      simpa only [one_mul] using
        (div_le_div_of_nonneg_left
          (show (0 : ℚ) ≤ n.succ by positivity) (mul_pos hnQ hnQ) hdenle)
    _ ≤ (2 * n : ℚ) / (n * n : ℚ) :=
      div_le_div_of_nonneg_right hnum (mul_pos hnQ hnQ).le
    _ = 2 / n := by field_simp

/-- The precision schedule gives interval width at most `2⁻ᵖ`. -/
theorem expInterval_precision (x : ℚ) (p : ℕ) (hx : |x| ≤ 1) :
    (expInterval x (expPrecisionOrder p)).width ≤ 1 / (2 : ℚ) ^ p := by
  let n := expPrecisionOrder p
  have hn : 0 < n := by simp [n, expPrecisionOrder]
  rw [expInterval_width]
  calc
    2 * expRadius x n ≤ 2 * (2 / n) := by
      gcongr
      exact expRadius_le_two_div x n hx hn
    _ = 1 / (2 : ℚ) ^ p := by
      simp [n, expPrecisionOrder, pow_add]
      field_simp
      ring

/-- Executable nonnegative lower approximation extracted from the certified
interval.  Clamping at zero is important for later rational normalization. -/
def expLowerApprox (x : ℚ) (p : ℕ) : ℚ :=
  max 0 (expInterval x (expPrecisionOrder p)).lower

theorem expLowerApprox_nonneg (x : ℚ) (p : ℕ) :
    0 ≤ expLowerApprox x p := le_max_left _ _

theorem expLowerApprox_le_exp (x : ℚ) (p : ℕ) (hx : |x| ≤ 1) :
    ((expLowerApprox x p : ℚ) : ℝ) ≤ Real.exp (x : ℝ) := by
  have hm := exp_mem_interval x (expPrecisionOrder p) hx
    (by simp [expPrecisionOrder])
  rw [show ((expLowerApprox x p : ℚ) : ℝ) =
    max 0 (((expInterval x (expPrecisionOrder p)).lower : ℚ) : ℝ) by
      simp [expLowerApprox]]
  apply max_le
  · exact Real.exp_pos _ |>.le
  · exact hm.1

/-- Absolute error of the clamped lower approximation is bounded by the
certified interval width. -/
theorem abs_expLowerApprox_sub_exp_le_width
    (x : ℚ) (p : ℕ) (hx : |x| ≤ 1) :
    |((expLowerApprox x p : ℚ) : ℝ) - Real.exp (x : ℝ)| ≤
      (((expInterval x (expPrecisionOrder p)).width : ℚ) : ℝ) := by
  let I := expInterval x (expPrecisionOrder p)
  have hm := exp_mem_interval x (expPrecisionOrder p) hx
    (by simp [expPrecisionOrder])
  have hlow := expLowerApprox_le_exp x p hx
  rw [abs_of_nonpos (sub_nonpos.mpr hlow)]
  by_cases hI : I.lower ≤ 0
  · have happ : expLowerApprox x p = 0 := by
      simp [expLowerApprox, I, max_eq_left hI]
    rw [happ]
    simp only [Rat.cast_zero, zero_sub, neg_nonpos, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hu : Real.exp (x : ℝ) ≤ (I.upper : ℝ) := hm.2
    have hwidth : ((I.width : ℚ) : ℝ) = (I.upper : ℝ) - (I.lower : ℝ) := by
      simp [RatInterval.width]
    rw [hwidth]
    have hlowR : (I.lower : ℝ) ≤ 0 := by exact_mod_cast hI
    linarith
  · have hI0 : 0 ≤ I.lower := le_of_not_ge hI
    have happ : expLowerApprox x p = I.lower := by
      simp [expLowerApprox, I, max_eq_right hI0]
    rw [happ]
    have hwidth : ((I.width : ℚ) : ℝ) = (I.upper : ℝ) - (I.lower : ℝ) := by
      simp [RatInterval.width]
    rw [hwidth]
    linarith [hm.2]

theorem abs_expLowerApprox_sub_exp_le (x : ℚ) (p : ℕ) (hx : |x| ≤ 1) :
    |((expLowerApprox x p : ℚ) : ℝ) - Real.exp (x : ℝ)| ≤
      1 / (2 : ℝ) ^ p := by
  calc
    |((expLowerApprox x p : ℚ) : ℝ) - Real.exp (x : ℝ)|
        ≤ (((expInterval x (expPrecisionOrder p)).width : ℚ) : ℝ) :=
      abs_expLowerApprox_sub_exp_le_width x p hx
    _ ≤ ((1 / (2 : ℚ) ^ p : ℚ) : ℝ) := by
      exact_mod_cast expInterval_precision x p hx
    _ = 1 / (2 : ℝ) ^ p := by norm_num

/-- The atanh-series center used to approximate `log q`. -/
def logCenter (q : ℚ) : ℚ := (q - 1) / (q + 1)

/-- The first `n` atanh-series terms for `log q`, computed in `ℚ`. -/
def logSeries (q : ℚ) (n : ℕ) : ℚ :=
  2 * ∑ i ∈ range n,
    logCenter q ^ (2 * i + 1) / (2 * i + 1 : ℚ)

/-- A rational error radius for the atanh-series approximation to `log q`. -/
def logRadius (q : ℚ) (n : ℕ) : ℚ :=
  2 * |logCenter q| ^ (2 * n + 1) /
    (1 - logCenter q ^ 2)

/-- A certified rational interval for `log q` when `q > 0`. -/
def logInterval (q : ℚ) (n : ℕ) : RatInterval where
  lower := logSeries q n - logRadius q n
  upper := logSeries q n + logRadius q n

lemma abs_logCenter_lt_one (q : ℚ) (hq : 0 < q) : |logCenter q| < 1 := by
  rw [abs_lt]
  have hden : 0 < q + 1 := by linarith
  constructor
  · unfold logCenter
    rw [lt_div_iff₀ hden]
    nlinarith
  · unfold logCenter
    rw [div_lt_iff₀ hden]
    nlinarith

lemma one_add_logCenter_div_one_sub (q : ℚ) (hq : 0 < q) :
    (1 + logCenter q) / (1 - logCenter q) = q := by
  unfold logCenter
  have hq1 : q + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma cast_logSeries (q : ℚ) (n : ℕ) :
    ((logSeries q n : ℚ) : ℝ) =
      2 * ∑ i ∈ range n,
        (logCenter q : ℝ) ^ (2 * i + 1) / (2 * i + 1 : ℝ) := by
  simp [logSeries]

lemma cast_logRadius (q : ℚ) (n : ℕ) :
    ((logRadius q n : ℚ) : ℝ) =
      2 * |(logCenter q : ℝ)| ^ (2 * n + 1) /
        (1 - (logCenter q : ℝ) ^ 2) := by
  simp [logRadius]

/-- Correctness of the executable logarithm interval for every positive rational. -/
theorem log_mem_interval (q : ℚ) (n : ℕ) (hq : 0 < q) :
    (logInterval q n).Contains (Real.log (q : ℝ)) := by
  let x : ℝ := (logCenter q : ℝ)
  have hx : |x| < 1 := by
    change |((logCenter q : ℚ) : ℝ)| < 1
    exact_mod_cast abs_logCenter_lt_one q hq
  have h := Real.sum_range_sub_log_div_le hx n
  have hratioR : (1 + x) / (1 - x) = (q : ℝ) := by
    change (1 + ((logCenter q : ℚ) : ℝ)) /
      (1 - ((logCenter q : ℚ) : ℝ)) = (q : ℝ)
    exact_mod_cast one_add_logCenter_div_one_sub q hq
  rw [hratioR] at h
  have hscaled := (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  have hrewrite :
      2 * |(1 / 2 : ℝ) * Real.log (q : ℝ) -
          ∑ i ∈ range n, x ^ (2 * i + 1) / (2 * i + 1 : ℝ)| =
        |Real.log (q : ℝ) -
          2 * ∑ i ∈ range n, x ^ (2 * i + 1) / (2 * i + 1 : ℝ)| := by
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), ← abs_mul]
    congr 1
    ring
  rw [hrewrite, ← cast_logSeries] at hscaled
  have hr :
      ((logRadius q n : ℚ) : ℝ) =
        2 * (|(logCenter q : ℝ)| ^ (2 * n + 1) /
          (1 - (logCenter q : ℝ) ^ 2)) := by
    rw [cast_logRadius]
    ring
  dsimp [x] at hscaled
  rw [← hr] at hscaled
  rcases abs_sub_le_iff.mp hscaled with ⟨hu, hl⟩
  constructor <;> simp only [RatInterval.Contains, logInterval,
    Rat.cast_sub, Rat.cast_add]
  · linarith
  · linarith

@[simp] theorem logInterval_width (q : ℚ) (n : ℕ) :
    (logInterval q n).width = 2 * logRadius q n := by
  simp [RatInterval.width, logInterval]
  ring

/-- For each positive rational input, the certified log intervals reach every
positive real accuracy.  The approximants themselves remain finite rational
computations for each returned order. -/
theorem exists_logInterval_precision (q : ℚ) (hq : 0 < q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, (((logInterval q n).width : ℚ) : ℝ) < ε := by
  let r : ℝ := |(logCenter q : ℝ)|
  have hr0 : 0 ≤ r := abs_nonneg _
  have hr1 : r < 1 := by
    change |((logCenter q : ℚ) : ℝ)| < 1
    exact_mod_cast abs_logCenter_lt_one q hq
  have hden : 0 < 1 - (logCenter q : ℝ) ^ 2 := by
    have ha := abs_lt.mp hr1
    nlinarith [sq_nonneg ((logCenter q : ℝ) - 1),
      sq_nonneg ((logCenter q : ℝ) + 1)]
  have htend : Tendsto (fun n : ℕ => r ^ (2 * n + 1)) atTop (𝓝 0) := by
    have hr2nonneg : 0 ≤ r ^ 2 := by positivity
    have hr2lt : r ^ 2 < 1 := by nlinarith [sq_nonneg (r - 1)]
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr2nonneg hr2lt
    have heq : (fun n : ℕ => r ^ (2 * n + 1)) =
        (fun n : ℕ => r * (r ^ 2) ^ n) := by
      funext n
      rw [show 2 * n + 1 = 1 + 2 * n by omega, pow_add, pow_one,
        pow_mul]
    rw [heq]
    simpa using
      (tendsto_const_nhds.mul hpow :
        Tendsto (fun n : ℕ => r * (r ^ 2) ^ n) atTop (𝓝 (r * 0)))
  have hscaled : Tendsto
      (fun n : ℕ => 4 * r ^ (2 * n + 1) /
        (1 - (logCenter q : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa using
      ((tendsto_const_nhds.mul htend).div_const
        (1 - (logCenter q : ℝ) ^ 2) :
        Tendsto
          (fun n : ℕ => 4 * r ^ (2 * n + 1) /
            (1 - (logCenter q : ℝ) ^ 2)) atTop
          (𝓝 (4 * 0 / (1 - (logCenter q : ℝ) ^ 2))))
  have hev := (tendsto_order.1 hscaled).2 ε hε
  rcases Filter.Eventually.exists hev with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [logInterval_width]
  simp only [Rat.cast_mul, Rat.cast_ofNat]
  change (2 : ℝ) * ((logRadius q n : ℚ) : ℝ) < ε
  rw [cast_logRadius]
  dsimp [r] at hn
  convert hn using 1 <;> ring

end MetricVoting.Computation


