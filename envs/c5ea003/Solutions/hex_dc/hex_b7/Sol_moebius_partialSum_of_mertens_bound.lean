-- Prove2me | solution 1 for moebius_partialSum_of_mertens_bound
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-01T20:50:37.019268+00:00
-- url     : https://prove2.me/submissions/a24b41da-cd76-4ed7-b995-8f7fdb1ad9b7

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff

open Finset Filter MeasureTheory Topology Complex Asymptotics
set_option backward.isDefEq.respectTransparency false in
private theorem orderedAbel {f : ℕ → ℂ} (hf : f 0 = 0) {r : ℝ} (hr : 0 ≤ r) {s : ℂ}
    (hs : r < s.re) 
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    ∃ L : ℂ, Tendsto (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (k : ℂ) ^ (-s) * f k) atTop (𝓝 L) := by
  have h₁ : (-s - 1).re + r < -1 := by
    rwa [sub_re, one_re, neg_re, neg_sub_left, neg_add_lt_iff_lt_add, add_neg_cancel_comm]
  have h₂ : s ≠ 0 := ne_zero_of_re_pos (hr.trans_lt hs)
  have h₃ (t : ℝ) (ht : t ∈ Set.Ici 1) : DifferentiableAt ℝ (fun x : ℝ ↦ (x : ℂ) ^ (-s)) t :=
    differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht).ne' (neg_ne_zero.mpr h₂)
  have h₄ : ∀ n, ∑ k ∈ Icc 0 n, f k = ∑ k ∈ Icc 1 n, f k := fun n ↦ by
    rw [← insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by aesop), hf, zero_add, zero_add]
  simp_rw [← h₄] at hO
  have h₅ (n : ℕ) : ∑ k ∈ Icc 0 n, (k : ℂ) ^ (-s) * f k =
      ∑ k ∈ Icc 1 n, (k : ℂ) ^ (-s) * f k := by
    rw [← insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by aesop), hf, mul_zero, zero_add, zero_add]
  simp_rw [← h₅]
  refine ⟨_, tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (f := fun x ↦ (x : ℂ) ^ (-s)) (l := 0)
    f hf h₃ ?_ ?_ ?_ (integrableAtFilter_rpow_atTop_iff.mpr h₁)⟩
  · refine (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi <|
      integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one
        (by simpa using hr.trans_lt hs)).locallyIntegrableOn
  · have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(s.re - r))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by rwa [sub_pos])).comp tendsto_natCast_atTop_atTop
    refine (IsBigO.mul_atTop_rpow_natCast_of_isBigO_rpow (-s.re) _ _ ?_ hO ?_).trans_tendsto hlim
    · exact isBigO_norm_left.mp <| (norm_ofReal_cpow_eventually_eq_atTop _).isBigO.natCast_atTop
    · linarith
  · refine .mul_atTop_rpow_of_isBigO_rpow (-(s + 1).re) r _ ?_ ?_ (by rw [← neg_re, neg_add'])
    · simpa [-neg_add_rev, neg_add'] using isBigO_deriv_ofReal_cpow_const_atTop _
    · exact (hO.comp_tendsto tendsto_nat_floor_atTop).trans <|
        isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0)


theorem solution (σ : ℝ) (hσ : 1/2 < σ)
    (hM : ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ ↦ ∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℝ)) =O[atTop]
      fun N ↦ (N : ℝ) ^ (1/2 + ε)) :
    ∃ L : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Icc 1 N,
      (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-σ)) atTop (𝓝 L) := by
  let ε := (σ - 1/2)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  let f : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.moebius n : ℝ) : ℂ)
  have hb : (fun N : ℕ ↦ ∑ n ∈ Icc 1 N, f n) =O[atTop]
      fun N ↦ (N : ℝ) ^ (1/2 + ε) := by
    apply isBigO_norm_left.mp
    simpa only [f, ← Complex.ofReal_sum, Complex.norm_real] using (hM ε he).norm_left
  obtain ⟨L, hL⟩ := orderedAbel (f := f) (s := (σ : ℂ)) (by simp [f])
    (by linarith : 0 ≤ 1/2 + ε) (by simp; dsimp [ε]; linarith) hb
  refine ⟨L.re, ?_⟩
  have eqn (N : ℕ) : (∑ k ∈ Icc 1 N, (k : ℂ) ^ (-(σ : ℂ)) * f k).re =
      ∑ k ∈ Icc 1 N, (ArithmeticFunction.moebius k : ℝ) * (k : ℝ) ^ (-σ) := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Complex.ofReal_cpow (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) (-σ)
    push_cast at hk'
    rw [← hk']
    simp [f, mul_comm]
  exact (Complex.continuous_re.continuousAt.tendsto.comp hL).congr (fun N ↦ eqn N)
