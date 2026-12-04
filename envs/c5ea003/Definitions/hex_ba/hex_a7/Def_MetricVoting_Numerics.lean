-- Prove2me | Definitions.hex_ba.hex_a7.Def_MetricVoting_Numerics
-- name    : MetricVoting_Numerics
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:13.329479+00:00
-- url     : https://prove2.me/theorems/baa74b5f-aa11-52fb-bc14-e391ec05a49d
-- title:
--   Certified bounded-randomness gap
-- statement:
--   This module verifies the conservative numerical calculation in
--   `app:br-consequence`.  All decimal constants are parsed as exact rationals;
--   no floating-point computation is used.

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified bounded-randomness gap

This module verifies the conservative numerical calculation in
`app:br-consequence`.  All decimal constants are parsed as exact rationals;
no floating-point computation is used.
-/

set_option autoImplicit false

namespace MetricVoting

noncomputable section

/-- The parameter `L_k = log (k / 4) / k` at `k = 11`. -/
def boundedRandomnessL : ℝ := Real.log ((11 : ℝ) / 4) / 11

def boundedRandomnessA (L : ℝ) : ℝ := 28 * L ^ 3 / 150000

def boundedRandomnessB (L : ℝ) : ℝ := L ^ 2 / 108

def boundedRandomnessC (L : ℝ) : ℝ := L / 2 - L ^ 2

def boundedRandomnessMu (L : ℝ) : ℝ := 1 - L ^ 2 / 2000

/-- Strongly consistent margin before rational rounding. -/
def boundedRandomnessStrongGap (L : ℝ) : ℝ :=
  (1 - boundedRandomnessMu L) * boundedRandomnessC L -
    boundedRandomnessMu L * boundedRandomnessA L

/-- Not-strongly-consistent margin before rational rounding. -/
def boundedRandomnessInconsistentGap (L : ℝ) : ℝ :=
  boundedRandomnessMu L *
      (boundedRandomnessB L - boundedRandomnessA L) -
    12 * (1 - boundedRandomnessMu L)

/-- The pre-rounding gap used in the manuscript. -/
def boundedRandomnessFixedGap : ℝ :=
  min (boundedRandomnessStrongGap boundedRandomnessL)
    (boundedRandomnessInconsistentGap boundedRandomnessL)

theorem log_eleven_div_four_gt :
    (101 : ℝ) / 100 < Real.log ((11 : ℝ) / 4) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 11 / 4)]
  rw [show (101 : ℝ) / 100 = 1 + 1 / 100 by norm_num, Real.exp_add]
  have hsmall : Real.exp ((1 : ℝ) / 100) < 1 / (1 - (1 : ℝ) / 100) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  calc
    Real.exp 1 * Real.exp ((1 : ℝ) / 100) <
        2.7182818286 * Real.exp ((1 : ℝ) / 100) :=
      mul_lt_mul_of_pos_right Real.exp_one_lt_d9 (Real.exp_pos _)
    _ < 2.7182818286 * (1 / (1 - (1 : ℝ) / 100)) :=
      mul_lt_mul_of_pos_left hsmall (by norm_num)
    _ < (11 : ℝ) / 4 := by norm_num

theorem log_eleven_div_four_lt :
    Real.log ((11 : ℝ) / 4) < (253 : ℝ) / 250 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 11 / 4)]
  rw [show (253 : ℝ) / 250 = 1 + 3 / 250 by norm_num, Real.exp_add]
  have hsmall : 1 + (3 : ℝ) / 250 < Real.exp ((3 : ℝ) / 250) :=
    by simpa [add_comm] using
      (Real.add_one_lt_exp (show (3 : ℝ) / 250 ≠ 0 by norm_num))
  calc
    (11 : ℝ) / 4 < 2.7182818283 * (1 + (3 : ℝ) / 250) := by norm_num
    _ < Real.exp 1 * (1 + (3 : ℝ) / 250) :=
      mul_lt_mul_of_pos_right Real.exp_one_gt_d9 (by norm_num)
    _ < Real.exp 1 * Real.exp ((3 : ℝ) / 250) :=
      mul_lt_mul_of_pos_left hsmall (Real.exp_pos _)

theorem boundedRandomnessL_mem :
    boundedRandomnessL ∈ Set.Ioo ((101 : ℝ) / 1100) ((23 : ℝ) / 250) := by
  unfold boundedRandomnessL
  constructor
  · have h := (div_lt_div_iff_of_pos_right
      (by norm_num : (0 : ℝ) < 11)).2 log_eleven_div_four_gt
    norm_num at h ⊢
    exact h
  · have h := (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 11)).2
      log_eleven_div_four_lt
    norm_num at h ⊢
    exact h

theorem boundedRandomnessStrongGap_eq (L : ℝ) :
    boundedRandomnessStrongGap L =
      L ^ 3 * (7 * L ^ 2 - 37500 * L + 4750) / 75000000 := by
  unfold boundedRandomnessStrongGap boundedRandomnessMu boundedRandomnessC
    boundedRandomnessA
  ring

theorem boundedRandomnessInconsistentGap_eq (L : ℝ) :
    boundedRandomnessInconsistentGap L =
      L ^ 2 *
        (63 * L ^ 3 - 3125 * L ^ 2 - 126000 * L + 2200000) /
          675000000 := by
  unfold boundedRandomnessInconsistentGap boundedRandomnessMu
    boundedRandomnessB boundedRandomnessA
  ring

/-- The strongly consistent margin alone yields the claimed final gap. -/
theorem boundedRandomnessStrongGap_bound :
    (59 : ℝ) / 10000000000 <
      (7 / 16 : ℝ) * boundedRandomnessStrongGap boundedRandomnessL := by
  let lo : ℝ := 101 / 1100
  let hi : ℝ := 23 / 250
  let L : ℝ := boundedRandomnessL
  have hL : L ∈ Set.Ioo lo hi := boundedRandomnessL_mem
  have hlo0 : 0 ≤ lo := by norm_num [lo]
  have hL0 : 0 ≤ L := hlo0.trans hL.1.le
  have hhi0 : 0 ≤ hi := hL0.trans hL.2.le
  have hL2lo : lo ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlo0 hL.1.le 2
  have hL3hi : L ^ 3 ≤ hi ^ 3 := pow_le_pow_left₀ hL0 hL.2.le 3
  have hL4 : 0 ≤ L ^ 4 := by positivity
  let q : ℝ :=
    (7 / 75000000) * L ^ 4 -
      (41249293 / 82500000000) * L ^ 3 +
      (1581321407 / 90750000000000) * L ^ 2 +
      (159713462107 / 99825000000000000) * L +
      16131059672807 / 109807500000000000000
  have hq : 0 < q := by
    dsimp [q]
    norm_num [lo, hi] at hL2lo hL3hi hL4 ⊢
    nlinarith
  have hfactor :
      boundedRandomnessStrongGap L - boundedRandomnessStrongGap lo =
        (L - lo) * q := by
    rw [boundedRandomnessStrongGap_eq, boundedRandomnessStrongGap_eq]
    dsimp [q, lo]
    ring
  have hmono : boundedRandomnessStrongGap lo <
      boundedRandomnessStrongGap L := by
    have hprod : 0 < (L - lo) * q :=
      mul_pos (sub_pos.mpr hL.1) hq
    linarith [hfactor]
  have hbase :
      (59 : ℝ) / 10000000000 <
        (7 / 16 : ℝ) * boundedRandomnessStrongGap lo := by
    norm_num [boundedRandomnessStrongGap, boundedRandomnessMu,
      boundedRandomnessC, boundedRandomnessA, lo]
  nlinarith

/-- The inconsistent-case margin is much larger than the claimed final gap. -/
theorem boundedRandomnessInconsistentGap_bound :
    (59 : ℝ) / 10000000000 <
      (7 / 16 : ℝ) *
        boundedRandomnessInconsistentGap boundedRandomnessL := by
  let lo : ℝ := 101 / 1100
  let hi : ℝ := 23 / 250
  let L : ℝ := boundedRandomnessL
  have hL : L ∈ Set.Ioo lo hi := boundedRandomnessL_mem
  have hlo0 : 0 ≤ lo := by norm_num [lo]
  have hL0 : 0 ≤ L := hlo0.trans hL.1.le
  have hL2lo : lo ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlo0 hL.1.le 2
  have hL2hi : L ^ 2 ≤ hi ^ 2 :=
    pow_le_pow_left₀ hL0 hL.2.le 2
  let bracket : ℝ :=
    63 * L ^ 3 - 3125 * L ^ 2 - 126000 * L + 2200000
  have hbracket : (2000000 : ℝ) ≤ bracket := by
    dsimp [bracket]
    have hL3 : 0 ≤ L ^ 3 := by positivity
    norm_num [hi] at hL2hi
    norm_num [hi] at hL
    nlinarith
  have hproduct : lo ^ 2 * (2000000 : ℝ) ≤ L ^ 2 * bracket :=
    mul_le_mul hL2lo hbracket (by norm_num) (by positivity)
  have hlower :
      lo ^ 2 * (2000000 : ℝ) / 675000000 ≤
        boundedRandomnessInconsistentGap L := by
    rw [boundedRandomnessInconsistentGap_eq]
    exact div_le_div_of_nonneg_right hproduct (by norm_num)
  have hbase :
      (59 : ℝ) / 10000000000 <
        (7 / 16 : ℝ) *
          (lo ^ 2 * (2000000 : ℝ) / 675000000) := by
    norm_num [lo]
  nlinarith

/-- The exact rational form of the manuscript claim
`(7 / 16) ζ_fixed(11) > 5.9 × 10⁻⁹`. -/
theorem explicitDistortionGap :
    (59 : ℝ) / 10000000000 <
      (7 / 16 : ℝ) * boundedRandomnessFixedGap := by
  unfold boundedRandomnessFixedGap
  rcases le_total
      (boundedRandomnessStrongGap boundedRandomnessL)
      (boundedRandomnessInconsistentGap boundedRandomnessL) with h | h
  · rw [min_eq_left h]
    exact boundedRandomnessStrongGap_bound
  · rw [min_eq_right h]
    exact boundedRandomnessInconsistentGap_bound

end

end MetricVoting


