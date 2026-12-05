-- Prove2me | solution 1 for Nonadditivity.CatalogueSubmission.noise_support_error_exponent
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T00:11:34.996892+00:00
-- url     : https://prove2.me/submissions/06fef0c2-9c80-4cf5-af7e-09a38ba146d2

import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

noncomputable section
namespace CapacityNoisePort
open Finset
open scoped Classical
private def maskMass {m : ℕ} (retention : ℝ) (b : Fin m → Bool) : ℝ := ∏ i, if b i then retention else 1 - retention
/-- Dimension over the prime field of the message space. -/
private def dimension (p m : ℕ) (retention W g : ℝ) : ℕ :=
  ⌊(m:ℝ)*(retention*W-g/2)/Real.logb 2 p⌋₊

private theorem log2_pos {p : ℕ} (hp : 2 ≤ p) : 0 < Real.logb 2 p := by
  have h : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  exact div_pos (Real.log_pos h) (Real.log_pos one_lt_two)

/-- Rounding down loses at most the number of bits in one field symbol. -/
private theorem dimension_rate (p m : ℕ) (hp : 2 ≤ p) (l W g : ℝ) :
    (m:ℝ)*(l*W-g/2)-Real.logb 2 p ≤ (dimension p m l W g : ℝ)*Real.logb 2 p := by
  have lower := Nat.lt_floor_add_one ((m:ℝ)*(l*W-g/2)/Real.logb 2 p)
  change _ < (dimension p m l W g : ℝ) + 1 at lower
  have h := (div_lt_iff₀ (log2_pos hp)).mp lower
  linarith

/-- Each wrong field message has collision probability `(k/p)^t` conditional
on a mask retaining `t` coordinates. The typical-mask cutoff leaves a
quarter of the per-coordinate gap in the exponent after the union bound. -/
private theorem typical_collisions (p k m t : ℕ) (hp : 2 ≤ p) (hk : 0 < k)
    (l W g : ℝ) (hW : W = Real.logb 2 ((p:ℝ)/k)) (hpos : 0 < W)
    (rate : g/2 ≤ l*W) (typical : (m:ℝ)*(l-g/(4*W)) ≤ t) :
    ((p^(dimension p m l W g)-1 : ℕ):ℝ)*((k:ℝ)/p)^t ≤
      (2:ℝ)^(-(m:ℝ)*g/4) := by
  let j := dimension p m l W g
  have pp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have kk : (0:ℝ) < k := by exact_mod_cast hk
  have logPos := log2_pos hp
  have floor := Nat.floor_le (div_nonneg
    (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr rate)) logPos.le)
  change (j:ℝ) ≤ (m:ℝ)*(l*W-g/2)/Real.logb 2 p at floor
  have jbits := (le_div_iff₀ logPos).mp floor
  have keep := mul_le_mul_of_nonneg_right typical hpos.le
  have identity : (m:ℝ)*(l-g/(4*W))*W = (m:ℝ)*(l*W-g/4) := by
    field_simp [hpos.ne']
  rw [identity] at keep
  have bits : (j:ℝ)*Real.logb 2 p-(t:ℝ)*W ≤ -(m:ℝ)*g/4 := by linarith only [jbits,keep]
  have base := mul_le_mul_of_nonneg_left bits (Real.log_pos one_lt_two).le
  have logP : Real.log 2 * Real.logb 2 p = Real.log p := by
    unfold Real.logb
    field_simp [(Real.log_pos one_lt_two).ne']
  have logNoise : Real.log ((k:ℝ)/p) = -(Real.log 2 * W) := by
    rw [hW, Real.logb,Real.log_div kk.ne' pp.ne',Real.log_div pp.ne' kk.ne']
    field_simp [(Real.log_pos one_lt_two).ne']
    ring
  have smaller : ((p^j-1 : ℕ):ℝ) ≤ (p:ℝ)^j := by
    exact_mod_cast (Nat.sub_le (p^j) 1)
  change ((p^j-1 : ℕ):ℝ)*((k:ℝ)/p)^t ≤ _
  apply (mul_le_mul_of_nonneg_right smaller (pow_nonneg (div_nonneg kk.le pp.le) _)).trans
  rw [←Real.log_le_log_iff (mul_pos (pow_pos pp _) (pow_pos (div_pos kk pp) _))
    (Real.rpow_pos_of_pos (by norm_num) _),Real.log_mul (pow_pos pp _).ne'
      (pow_pos (div_pos kk pp) _).ne',Real.log_pow,Real.log_pow,
      Real.log_rpow (by norm_num : (0:ℝ)<2),logNoise,←logP]
  linarith only [base]

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal NNReal

private def retained {m : ℕ} (b : Fin m → Bool) : ℕ := (univ.filter (fun i => b i)).card

private theorem bernoulli_mgf {l : ℝ} (lo : 0 ≤ l) (hi : l ≤ 1) (t : ℝ) :
    (∑ b : Bool, (if b then l else 1-l) * Real.exp (t * (l - if b then 1 else 0))) ≤
      Real.exp (t^2/8) := by
  let q : ℝ≥0 := ⟨l,lo⟩
  have hq : q ≤ 1 := hi
  let μ := (PMF.bernoulli q hq).toMeasure
  let X (b : Bool) : ℝ := l - if b then 1 else 0
  have integral (f : Bool → ℝ) : ∫ b, f b ∂μ = (1-l)*f false + l*f true := by
    rw [PMF.integral_eq_sum]
    simp [q, NNReal.coe_sub hq, add_comm]
    rfl
  have mean : ∫ b, X b ∂μ = 0 := by rw [integral]; simp [X]; ring
  have bounds : ∀ᵐ b ∂μ, X b ∈ Set.Icc (l-1) l := ae_of_all _ (by intro b; cases b <;> simp [X])
  have subG := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (X := X) (measurable_of_finite X).aemeasurable bounds mean
  have mg := subG.mgf_le t
  rw [mgf, integral] at mg
  convert mg using 1
  · simp [X, add_comm]
  · congr 1
    simp
    ring

private theorem mask_lower_tail {m : ℕ} {l a : ℝ} (lo : 0 ≤ l) (hi : l ≤ 1) (ha : 0 ≤ a) :
    (∑ b : Fin m → Bool, if (retained b : ℝ) < m*(l-a) then maskMass l b else 0) ≤
      Real.exp (-(2*(m:ℝ)*a^2)) := by
  let t := 4*a
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let weight (b : Bool) : ℝ := if b then l else 1-l
  have wpos (b : Bool) : 0 ≤ weight b := by cases b <;> simp [weight, lo, hi]
  have step (b : Fin m → Bool) :
      (if (retained b : ℝ) < m*(l-a) then maskMass l b else 0) ≤
        Real.exp (-(t*m*a)) *
          ∏ i, weight (b i) * Real.exp (t*(l - if b i then 1 else 0)) := by
    have mass : 0 ≤ maskMass l b := Finset.prod_nonneg (fun i _ => wpos (b i))
    rw [prod_mul_distrib, ← Real.exp_sum]
    change _ ≤ _ * (maskMass l b * _)
    have count : (∑ i, (if b i then 1 else 0 : ℝ)) = retained b := by simp [retained]
    rw [← mul_left_comm, ← Real.exp_add, ← mul_sum, sum_sub_distrib, count]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs with hb
    · apply le_mul_of_one_le_right mass
      apply Real.one_le_exp_iff.mpr
      nlinarith [mul_nonneg ht (sub_nonneg.mpr hb.le)]
    · exact mul_nonneg mass (Real.exp_pos _).le
  calc
    _ ≤ ∑ b : Fin m → Bool, _ := sum_le_sum (fun b _ => step b)
    _ = Real.exp (-(t*m*a)) * (∑ b : Bool, weight b * Real.exp (t*(l-if b then 1 else 0)))^m := by
      rw [← mul_sum, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => weight b * Real.exp (t*(l-if b then 1 else 0)))]
      simp
    _ ≤ Real.exp (-(t*m*a)) * (Real.exp (t^2/8))^m := by
      gcongr
      exact bernoulli_mgf lo hi t
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp [t]; ring


end CapacityNoisePort
open CapacityNoisePort Finset
open scoped Classical

theorem solution {p m : ℕ} [Fact p.Prime] (l g : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1)
    (hg : 0 < g) (hW : 0 < Real.logb 2 ((p:ℝ)/Nat.sqrt p))
    (rate : g/2 ≤ l*Real.logb 2 ((p:ℝ)/Nat.sqrt p)) :
    let W := Real.logb 2 ((p:ℝ)/Nat.sqrt p)
    let j := ⌊(m:ℝ)*(l*W-g/2)/Real.logb 2 p⌋₊
    (∑ b : Fin m → Bool, (∏ i, if b i then l else 1-l) *
      min 1 (((p^j-1 : ℕ):ℝ) * ((Nat.sqrt p:ℝ)/p)^((Finset.univ.filter (fun i => b i)).card))) ≤
      Real.exp (-(m:ℝ)*g^2/(8*W^2)) + (2:ℝ)^(-(m:ℝ)*g/4) := by
  intro W j
  let a := g/(4*W)
  let small := (2:ℝ)^(-(m:ℝ)*g/4)
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have mass0 (b : Fin m → Bool) : 0 ≤ maskMass l b :=
    prod_nonneg (fun _ _ => by split <;> linarith)
  have total : ∑ b : Fin m → Bool, maskMass l b = 1 := by
    unfold maskMass
    rw [← Fintype.prod_sum (fun (_ : Fin m) (bit : Bool) => if bit then l else 1-l)]
    simp
  have small0 : 0 ≤ small := (Real.rpow_pos_of_pos (by norm_num) _).le
  have each (b : Fin m → Bool) :
      maskMass l b * min 1 (((p^j-1:ℕ):ℝ)*((Nat.sqrt p:ℝ)/p)^(retained b)) ≤
        (if (retained b:ℝ) < m*(l-a) then maskMass l b else 0) +
          maskMass l b * small := by
    split_ifs with low
    · exact le_add_of_le_of_nonneg
        ((mul_le_mul_of_nonneg_left (min_le_left _ _) (mass0 b)).trans_eq (mul_one _))
        (mul_nonneg (mass0 b) small0)
    · rw [zero_add]
      apply mul_le_mul_of_nonneg_left _ (mass0 b)
      exact (min_le_right _ _).trans (typical_collisions p (Nat.sqrt p) m (retained b)
        (Fact.out : p.Prime).two_le (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos)
        l W g rfl hW rate (le_of_not_gt low))
  have bound := sum_le_sum (s := univ) (fun b _ => each b)
  rw [sum_add_distrib, ← sum_mul, total, one_mul] at bound
  apply bound.trans
  refine add_le_add ?_ (le_refl small)
  apply (mask_lower_tail (m := m) lo hi ha).trans_eq
  congr 1
  dsimp [a]
  field_simp
  ring
