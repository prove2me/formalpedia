-- Prove2me | Definitions.hex_7a.hex_68.Def_MetricVoting_LowerBounds_PrivacyRecurrence
-- name    : MetricVoting_LowerBounds_PrivacyRecurrence
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:10.898282+00:00
-- url     : https://prove2.me/theorems/7a682ed1-a141-54b8-b5be-3cc904d541e2
-- title:
--   The recurrence behind the approximate-DP lower bound
-- statement:
--   This file isolates the analytic part of `prop:privacy-lower` from the social-choice
--   construction.  A one-sided affine recurrence is iterated exactly, after which positivity
--   of the finite exponential sum gives the lower bound on `delta`.

import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false

/-!
# The recurrence behind the approximate-DP lower bound

This file isolates the analytic part of `prop:privacy-lower` from the social-choice
construction.  A one-sided affine recurrence is iterated exactly, after which positivity
of the finite exponential sum gives the lower bound on `delta`.
-/

open scoped BigOperators

namespace MetricVoting.LowerBounds.PrivacyRecurrence

/-- The finite exponential sum in `prop:privacy-lower`. -/
noncomputable def exponentialSum (n : ℕ) (ε : ℝ) : ℝ :=
  ∑ j : Fin n, Real.exp ((j : ℝ) * ε)

theorem exponentialSum_eq_range (n : ℕ) (ε : ℝ) :
    exponentialSum n ε = ∑ j ∈ Finset.range n, Real.exp ((j : ℝ) * ε) := by
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Real.exp ((j : ℝ) * ε)) n

theorem exponentialSum_pos {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    0 < exponentialSum n ε := by
  rw [exponentialSum_eq_range]
  exact Finset.sum_pos' (fun j _ ↦ (Real.exp_pos ((j : ℝ) * ε)).le)
    ⟨0, Finset.mem_range.mpr (lt_of_lt_of_le Nat.zero_lt_one hn),
      Real.exp_pos ((↑(0 : ℕ) : ℝ) * ε)⟩

/-- Exact finite iteration of a one-sided affine recurrence. -/
theorem iterate_affine_recurrence {q : ℕ → ℝ} {a δ : ℝ} {n k : ℕ}
    (ha : 0 ≤ a) (hk : k ≤ n)
    (hstep : ∀ t < n, q (t + 1) ≤ a * q t + δ) :
    q k ≤ a ^ k * q 0 + δ * ∑ j ∈ Finset.range k, a ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk' : k ≤ n := (Nat.le_succ k).trans hk
      calc
        q (k + 1) ≤ a * q k + δ := hstep k (Nat.lt_of_succ_le hk)
        _ ≤ a * (a ^ k * q 0 + δ * ∑ j ∈ Finset.range k, a ^ j) + δ := by
          gcongr
          exact ih hk'
        _ = a ^ (k + 1) * q 0 + δ * ∑ j ∈ Finset.range (k + 1), a ^ j := by
          rw [geom_sum_succ]
          ring

/-- Iterating the DP recurrence from `p 0 = 0` to `p n = 1` bounds the terminal
probability by `delta` times the finite exponential sum. -/
theorem one_le_delta_mul_exponentialSum {n : ℕ}
    (p : Fin (n + 1) → ℝ) (ε δ : ℝ)
    (hp0 : p ⟨0, Nat.zero_lt_succ n⟩ = 0)
    (hpn : p ⟨n, Nat.lt_succ_self n⟩ = 1)
    (hstep : ∀ t (ht : t < n),
      p ⟨t + 1, Nat.succ_lt_succ ht⟩ ≤
        Real.exp ε * p ⟨t, ht.trans (Nat.lt_succ_self n)⟩ + δ) :
    1 ≤ δ * exponentialSum n ε := by
  let q : ℕ → ℝ := fun t ↦ if ht : t < n + 1 then p ⟨t, ht⟩ else 0
  have hqstep : ∀ t < n, q (t + 1) ≤ Real.exp ε * q t + δ := by
    intro t ht
    have ht' : t < n + 1 := ht.trans (Nat.lt_succ_self n)
    simpa only [q, dif_pos (Nat.succ_lt_succ ht), dif_pos ht'] using hstep t ht
  have hiter := iterate_affine_recurrence (q := q) (a := Real.exp ε) (δ := δ)
    (n := n) (k := n) (Real.exp_pos ε).le le_rfl hqstep
  rw [exponentialSum_eq_range]
  simpa only [q, dif_pos (Nat.lt_succ_self n), dif_pos (Nat.zero_lt_succ n), hp0, hpn,
    mul_zero, zero_add, Real.exp_nat_mul] using hiter

/-- Analytic core of `prop:privacy-lower`: no probability-specific assumptions on the
intermediate values are needed. -/
theorem delta_ge_inv_exponentialSum {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → ℝ) (ε δ : ℝ)
    (hp0 : p ⟨0, Nat.zero_lt_succ n⟩ = 0)
    (hpn : p ⟨n, Nat.lt_succ_self n⟩ = 1)
    (hstep : ∀ t (ht : t < n),
      p ⟨t + 1, Nat.succ_lt_succ ht⟩ ≤
        Real.exp ε * p ⟨t, ht.trans (Nat.lt_succ_self n)⟩ + δ) :
    (exponentialSum n ε)⁻¹ ≤ δ := by
  have hsum := exponentialSum_pos hn ε
  have hone := one_le_delta_mul_exponentialSum p ε δ hp0 hpn hstep
  calc
    (exponentialSum n ε)⁻¹ = 1 / exponentialSum n ε := by rw [one_div]
    _ ≤ δ := (div_le_iff₀ hsum).mpr (by simpa [mul_comm] using hone)

/-- Under `0 ≤ ε ≤ c / n`, every term in the exponential sum is at most
`exp c`, so the reciprocal sum is at least `exp (-c) / n`. -/
theorem inv_exponentialSum_ge_exp_neg_div {n : ℕ} (hn : 1 ≤ n)
    {ε c : ℝ} (hε : 0 ≤ ε)
    (hεc : ε ≤ c / (n : ℝ)) :
    Real.exp (-c) / (n : ℝ) ≤ (exponentialSum n ε)⁻¹ := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt hn)
  have hsum_pos := exponentialSum_pos hn ε
  have hnexp_pos : 0 < (n : ℝ) * Real.exp c := mul_pos hnreal (Real.exp_pos c)
  have hterm : ∀ j : Fin n, Real.exp ((j : ℝ) * ε) ≤ Real.exp c := by
    intro j
    apply Real.exp_le_exp.mpr
    calc
      (j : ℝ) * ε ≤ (n : ℝ) * ε := by
        gcongr
        exact_mod_cast j.isLt.le
      _ ≤ (n : ℝ) * (c / (n : ℝ)) := by gcongr
      _ = c := by field_simp
  have hsum_le : exponentialSum n ε ≤ (n : ℝ) * Real.exp c := by
    rw [exponentialSum]
    calc
      ∑ j : Fin n, Real.exp ((j : ℝ) * ε) ≤ ∑ _j : Fin n, Real.exp c :=
        Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (n : ℝ) * Real.exp c := by simp
  have hinv : ((n : ℝ) * Real.exp c)⁻¹ ≤ (exponentialSum n ε)⁻¹ :=
    (inv_le_inv₀ hnexp_pos hsum_pos).mpr hsum_le
  calc
    Real.exp (-c) / (n : ℝ) = ((n : ℝ) * Real.exp c)⁻¹ := by
      rw [Real.exp_neg]
      field_simp
    _ ≤ (exponentialSum n ε)⁻¹ := hinv

/-- The `epsilon = O(1/n)` consequence of the recurrence lower bound. -/
theorem delta_ge_exp_neg_div {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → ℝ) {ε δ c : ℝ}
    (hε : 0 ≤ ε) (_hδ : 0 ≤ δ) (_hc : 0 ≤ c)
    (hp0 : p ⟨0, Nat.zero_lt_succ n⟩ = 0)
    (hpn : p ⟨n, Nat.lt_succ_self n⟩ = 1)
    (hstep : ∀ t (ht : t < n),
      p ⟨t + 1, Nat.succ_lt_succ ht⟩ ≤
        Real.exp ε * p ⟨t, ht.trans (Nat.lt_succ_self n)⟩ + δ)
    (hεc : ε ≤ c / (n : ℝ)) :
    Real.exp (-c) / (n : ℝ) ≤ δ := by
  exact (inv_exponentialSum_ge_exp_neg_div hn hε hεc).trans
    (delta_ge_inv_exponentialSum hn p ε δ hp0 hpn hstep)

end MetricVoting.LowerBounds.PrivacyRecurrence


