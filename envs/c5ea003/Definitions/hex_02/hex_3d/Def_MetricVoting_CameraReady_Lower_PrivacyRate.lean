-- Prove2me | Definitions.hex_02.hex_3d.Def_MetricVoting_CameraReady_Lower_PrivacyRate
-- name    : MetricVoting_CameraReady_Lower_PrivacyRate
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:02:47.117477+00:00
-- url     : https://prove2.me/theorems/023de942-c4be-5bc0-b1ae-f83401ddba2d
-- title:
--   Lower bound on the privacy parameter
-- statement:
--   Combines the group bounds for small and large voter groups to obtain the privacy rate.

import Definitions.hex_09.hex_61.Def_MetricVoting_CameraReady_Lower_PrivacyGroup
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

namespace MetricVoting.CameraReady.Lower

noncomputable section

def privacyRateConstant (a : ℕ) : ℝ :=
  min (Real.log 2 / (4 * Real.log a)) (1 / 3)

theorem privacyRateConstant_pos {a : ℕ} (ha : 1 < a) : 0 < privacyRateConstant a := by
  have hlog : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
  unfold privacyRateConstant
  exact lt_min (by positivity) (by norm_num)

private theorem small_group_privacy {n q b a : ℕ} {α ε : ℝ}
    (hε : 0 ≤ ε) (hn : 0 < n) (hq : 0 < q) (ha : 0 < a)
    (hbase : 16 ≤ α * (a : ℝ)) (hqa : a ≤ q) (hbq : b * q ≤ 2 * n)
    (hbound : α / 2 ≤ Real.exp ε ^ b / a +
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range b, Real.exp ε ^ i) :
    Real.log 2 * (q : ℝ) ≤ 2 * n * ε := by
  have ht : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hnr : 0 < (n : ℝ) := by positivity
  have har : 0 < (a : ℝ) := by positivity
  have hqr : 0 < (q : ℝ) := by positivity
  have hsize : (b : ℝ) * a ≤ 2 * n := by
    exact_mod_cast (le_trans (Nat.mul_le_mul_left b hqa) hbq)
  have hsum : ∑ i ∈ Finset.range b, Real.exp ε ^ i ≤ b * Real.exp ε ^ b := by
    calc
      _ ≤ ∑ _i ∈ Finset.range b, Real.exp ε ^ b := by
        apply Finset.sum_le_sum
        exact fun i hi => pow_le_pow_right₀ ht (Finset.mem_range.mp hi).le
      _ = _ := by simp
  have hcoeff : (1 / (n : ℝ)) * b ≤ 2 / a := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hnr har]
    exact hsize
  have htwo : 2 ≤ Real.exp ε ^ b := by
    have htotal : α / 2 ≤ (3 / (a : ℝ)) * Real.exp ε ^ b := calc
      _ ≤ _ := hbound
      _ ≤ Real.exp ε ^ b / a + 1 / (n : ℝ) * (b * Real.exp ε ^ b) := by
        gcongr
      _ ≤ Real.exp ε ^ b / a + (2 / (a : ℝ)) * Real.exp ε ^ b := by
        rw [← mul_assoc]
        gcongr
      _ = _ := by ring
    have hmul := mul_le_mul_of_nonneg_right htotal har.le
    field_simp at hmul
    linarith
  have hlog : Real.log 2 ≤ b * ε := by
    apply (Real.log_le_iff_le_exp (by norm_num)).2
    simpa [Real.exp_nat_mul] using htwo
  have hsize' : (b : ℝ) * q ≤ 2 * n := by exact_mod_cast hbq
  calc
    _ ≤ (b * ε) * q := mul_le_mul_of_nonneg_right hlog hqr.le
    _ = (b * q) * ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize' hε

private theorem large_group_privacy {n a j : ℕ} {α ε : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hna : a ≤ n) (hbase : 16 ≤ α * (a : ℝ))
    (hbound : α / 2 ≤ Real.exp ε / (a : ℝ) ^ (j + 2) + 1 / (n : ℝ)) :
    ((j : ℝ) + 1) * Real.log a ≤ ε := by
  have har : 0 < (a : ℝ) := by positivity
  have hnr : 0 < (n : ℝ) := by positivity
  have hinv : 1 / (n : ℝ) ≤ 1 / (a : ℝ) :=
    one_div_le_one_div_of_le har (by exact_mod_cast hna)
  have hg : 4 / (a : ℝ) ≤ α := (div_le_iff₀ har).2 (by linarith)
  have hsmall : 1 / (a : ℝ) ≤ Real.exp ε / (a : ℝ) ^ (j + 2) := by
    linarith [show 4 / (a : ℝ) = 4 * (1 / a) by ring]
  have hcompare := (div_le_div_iff₀ har (pow_pos har (j+2))).mp hsmall
  have hpow : (a : ℝ) ^ (j + 1) ≤ Real.exp ε := by
    apply (mul_le_mul_iff_left₀ har).mp
    simpa only [pow_succ (a : ℝ) (j+1), one_mul] using hcompare
  have h := (Real.log_le_iff_le_exp (pow_pos har (j+1))).2 hpow
  simpa [Real.log_pow] using h

theorem privacy_rate_of_group_bounds {m n a : ℕ} {α ε : ℝ}
    (ha : 1 < a) (hm : a ^ a ≤ m) (hna : a ≤ n)
    (hbase : 16 ≤ α * (a : ℝ)) (hε : 0 ≤ ε)
    (groups : ∀ (q s b : ℕ), 0 < q → q ≤ n → 0 < s → s ^ q ≤ m →
      (n + q - 1) / q ≤ b →
      α / 2 ≤ Real.exp ε ^ b / s +
        (1 / (n : ℝ)) * ∑ i ∈ Finset.range b, Real.exp ε ^ i) :
    privacyRateConstant a * (Real.log m / n) ≤ ε := by
  let k := Nat.log a m
  have ha0 : 0 < a := by omega
  have hm0 : 0 < m := (Nat.pow_pos ha0).trans_le hm
  have hn0 : 0 < n := by omega
  have hnr : 0 < (n : ℝ) := by positivity
  have hk : a ≤ k := Nat.le_log_of_pow_le ha hm
  have hkm : a ^ k ≤ m := Nat.pow_log_le_self a hm0.ne'
  have hlog : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
  have hlm : Real.log m ≤ ((k : ℝ) + 1) * Real.log a := by
    have hl : (m : ℝ) ≤ (a : ℝ) ^ (k+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self ha m).le
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hl
  have hrate : 0 ≤ Real.log (m : ℝ) / n := by
    apply div_nonneg (Real.log_nonneg _) hnr.le
    exact_mod_cast hm0
  by_cases hkn : k < 2 * n
  · let q := min k n
    let b := (n+q-1)/q
    have hqa : a ≤ q := le_min hk hna
    have hq : 0 < q := ha0.trans_le hqa
    have hqn : q ≤ n := min_le_right _ _
    have hqb : b*q ≤ 2*n :=
      (Nat.div_mul_le_self (n+q-1) q).trans (by omega)
    have hm' : a ^ q ≤ m := (Nat.pow_le_pow_right ha0 (min_le_left _ _)).trans hkm
    have hbound := small_group_privacy hε hn0 hq ha0 hbase hqa hqb
      (groups q a b hq hqn ha0 hm' le_rfl)
    have hkq : k+1 ≤ 2*q := by dsimp [q]; omega
    have hlm' : Real.log m ≤ (2 * q) * Real.log a :=
      hlm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkq) hlog.le)
    calc
      _ ≤ (Real.log 2 / (4 * Real.log a)) * (Real.log m / n) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hrate
      _ ≤ (Real.log 2 / (4 * Real.log a)) * ((2 * q) * Real.log a / n) := by
        gcongr
      _ = (Real.log 2 * q) / (2*n) := by field_simp; ring
      _ ≤ ε := (div_le_iff₀ (by positivity)).2 (by linarith)
  · obtain ⟨j, hj⟩ : ∃ j, k / n = j + 2 := by
      refine ⟨k/n-2, ?_⟩
      have : 2 ≤ k / n := (Nat.le_div_iff_mul_le hn0).2 (by omega)
      omega
    have hncard : (a ^ (j + 2)) ^ n ≤ m := by
      rw [← pow_mul, ← hj]
      exact (Nat.pow_le_pow_right ha0 (Nat.div_mul_le_self k n)).trans hkm
    have hceil : (n+n-1)/n ≤ 1 := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hn0).2
      omega
    have hbound := groups n (a ^ (j+2)) 1 hn0 le_rfl (pow_pos ha0 _) hncard hceil
    have hlarge := large_group_privacy hn0 ha0 hna hbase (by simpa using hbound)
    have hkl : k+1 ≤ n*(j+3) := by
      simpa only [Nat.mul_comm] using
        (Nat.div_lt_iff_lt_mul hn0).1 (show k/n < j+3 by omega)
    have hlm' : Real.log m ≤ ((n : ℝ) * (j+3)) * Real.log a :=
      hlm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkl) hlog.le)
    calc
      _ ≤ (1/3 : ℝ) * (Real.log m / n) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hrate
      _ ≤ (1/3 : ℝ) * (n * (j+3) * Real.log a / n) := by gcongr
      _ = ((j:ℝ) + 3) / 3 * Real.log a := by field_simp
      _ ≤ ((j:ℝ)+1) * Real.log a := by gcongr; linarith
      _ ≤ ε := hlarge

end

end MetricVoting.CameraReady.Lower


