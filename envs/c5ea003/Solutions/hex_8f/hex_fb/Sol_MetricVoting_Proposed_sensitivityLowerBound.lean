-- Prove2me | solution 1 for MetricVoting.Proposed.sensitivityLowerBound
-- status  : ACCEPTED   (prove)
-- author  : @ssakaue
-- created : 2026-12-04T07:31:56.858436+00:00
-- url     : https://prove2.me/submissions/b39b7b3e-0128-4296-a114-14e4122b509a

import Definitions.hex_b7.hex_34.Def_MetricVoting_CameraReady_Lower_Common
import Definitions.hex_2f.hex_88.Def_MetricVoting_CameraReady_Lower_SensitivityStep

set_option autoImplicit false

namespace MetricVoting.Proposed

open CameraReady.Lower
open scoped ENNReal

noncomputable section

universe v

private theorem deletion_rate_of_group_bounds {m n a : ℕ} {α s : ℝ}
    (hα : 0 < α) (ha : 1 < a) (ham : a ≤ m) (hn : 0 < n)
    (haα : 4 ≤ α * (a : ℝ)) (hs : 0 ≤ s)
    (groups : ∀ (q : ℕ), 0 < q → q ≤ n → a ^ q ≤ m →
      α / 2 ≤ 1 / (a : ℝ) + ((n + q - 1) / q : ℕ) * s) :
    α / (16 * (a : ℝ)) * min 1 (logRate m n) ≤ s := by
  let k := Nat.log a m
  let q := min k n
  let b := (n + q - 1) / q
  have ha0 : 0 < a := by omega
  have hm0 : 0 < m := ha0.trans_le ham
  have hk : 1 ≤ k := Nat.le_log_of_pow_le ha (by simpa using ham)
  have hq : 0 < q := lt_min (by omega) hn
  have hqn : q ≤ n := min_le_right _ _
  have hqk : q ≤ k := min_le_left _ _
  have hpow : a ^ q ≤ m :=
    (Nat.pow_le_pow_right ha0 hqk).trans (Nat.pow_log_le_self a hm0.ne')
  have hqb : b * q ≤ 2 * n :=
    (Nat.div_mul_le_self (n+q-1) q).trans (by omega)
  have har : 0 < (a : ℝ) := by positivity
  have hnr : 0 < (n : ℝ) := by positivity
  have hqr : 0 < (q : ℝ) := by positivity
  have hinv : 1 / (a : ℝ) ≤ α / 4 := (div_le_iff₀ har).2 (by linarith)
  have hgroup := groups q hq hqn hpow
  change α / 2 ≤ 1 / (a : ℝ) + (b : ℝ) * s at hgroup
  have hbs : α / 4 ≤ (b : ℝ) * s := by linarith
  have hb : (b : ℝ) ≤ (2 * n : ℝ) / q := (le_div_iff₀ hqr).2 (by exact_mod_cast hqb)
  have hscaled : α / 8 * (q / (n : ℝ)) ≤ s := by
    have hm := hbs.trans (mul_le_mul_of_nonneg_right hb hs)
    rw [div_mul_eq_mul_div, le_div_iff₀ hqr] at hm
    rw [← mul_div_assoc, div_le_iff₀ hnr]
    nlinarith only [hm]
  have hlog : Real.log (m : ℝ) ≤ (2 * a : ℝ) * k := by
    have hl : (m : ℝ) ≤ (a : ℝ) ^ (k + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self ha m).le
    calc
      _ ≤ Real.log ((a : ℝ) ^ (k + 1)) := Real.log_le_log (by positivity) hl
      _ = ((k : ℝ) + 1) * Real.log (a : ℝ) := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ ((k : ℝ) + 1) * a := by
        gcongr
        exact (Real.log_le_sub_one_of_pos har).trans (by linarith)
      _ ≤ (2 * a : ℝ) * k := by
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith only [mul_nonneg har.le (sub_nonneg.mpr hk')]
  have hmin : min 1 (logRate m n) ≤ (2 * a : ℝ) * (q / (n : ℝ)) := by
    by_cases hkn : k ≤ n
    · rw [show q = k from min_eq_left hkn, ← mul_div_assoc]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right hlog hnr.le)
    · rw [show q = n from min_eq_right (le_of_not_ge hkn), div_self hnr.ne', mul_one]
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      exact (min_le_left _ _).trans (by linarith)
  calc
    _ ≤ (α / (16 * (a : ℝ))) * ((2 * a : ℝ) * (q / (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hmin (by positivity)
    _ = α / 8 * (q / (n : ℝ)) := by field_simp; ring
    _ ≤ s := hscaled



end

end MetricVoting.Proposed

open MetricVoting MetricVoting.Proposed
open scoped BigOperators Classical ENNReal
set_option autoImplicit false
universe v

open MetricVoting.CameraReady.Lower

theorem solution : SensitivityLowerBound.{v} := by
  intro α hα hα₂
  let a := max 2 ⌈4 / α⌉₊
  have ha : 1 < a := by
    have : 2 ≤ a := le_max_left _ _
    omega
  have haα : 4 ≤ α * (a : ℝ) := by
    have hc : 4 / α ≤ (a : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 ⌈4 / α⌉₊))
    have h := (div_le_iff₀ hα).mp hc
    simpa [mul_comm] using h
  refine ⟨α / (16 * (a : ℝ)), a, by positivity, ?_⟩
  intro C _ _ hcard G hG n hn
  by_cases htop : Sensitivity.worstCaseSensitivity G n hn = ⊤
  · rw [htop]; exact le_top
  · have hn' : 0 < n := by omega
    letI : NeZero n := ⟨hn'.ne'⟩
    apply (ENNReal.ofReal_le_iff_le_toReal htop).2
    apply deletion_rate_of_group_bounds hα ha hcard hn' haα ENNReal.toReal_nonneg
    intro q hq hqn hpow
    have ha0 : 0 < a := by omega
    exact group_bound G hα₂ (hG (Fin n)) hq hqn ha0 hpow le_rfl
      (by norm_num : (0 : ℝ) ≤ 1) (by
        intro σ τ D hcard' hsame S
        simpa only [one_mul] using
          event_group_replacement_le_sensitivity G hn htop σ τ D hcard' hsame S)
