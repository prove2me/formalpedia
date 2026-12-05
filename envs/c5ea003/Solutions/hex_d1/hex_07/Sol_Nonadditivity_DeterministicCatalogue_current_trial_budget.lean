-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.current_trial_budget
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:41.326043+00:00
-- url     : https://prove2.me/submissions/dd4689c0-cb7e-487e-af85-8a3ac3a0dec6

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic
import Theorems.hex_23.hex_4a.Thm_Nonadditivity_DeterministicCatalogue_query_rejection_cost
import Theorems.hex_1c.hex_0e.Thm_Nonadditivity_DeterministicCatalogue_wide_width_scale
import Theorems.hex_70.hex_56.Thm_Nonadditivity_QualitativeParameters_wide_channel_parameters

/-! Finite contact estimates for Lemmas S7 and S9. -/
namespace Nonadditivity.SMContactRates

/-- With the manuscript's interval size, the retention probability is at least one half. -/
theorem retention_half {p : ℕ} (hp : 1 < p) :
    let k : ℝ := Nat.sqrt p
    1/2 ≤ (p-k)/(p+k^2-2*k) := by
  intro k
  have primeSize : (1:ℝ) < p := by exact_mod_cast hp
  have square : k^2 ≤ p := by dsimp only [k]; exact_mod_cast Nat.sqrt_le' p
  have denominator : 0 < (p:ℝ)+k^2-2*k := by nlinarith only [primeSize, sq_nonneg (k-1)]
  apply (le_div_iff₀ denominator).mpr
  linarith only [square]











end Nonadditivity.SMContactRates

/-! Contact parameters for the range of primes in the revised Letter. -/
noncomputable section
namespace Nonadditivity.QualitativeParameters





theorem retention_current {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 336 ≤ Q.L) :
    0.4999 ≤ 1-Q.l := by linarith only [(wide_channel_parameters Q big).2.1]

theorem theta_current {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 336 ≤ Q.L) :
    Q.theta ≤ 0.501*Q.L := (wide_channel_parameters Q big).2.2.1

end Nonadditivity.QualitativeParameters

end

/-! Explicit comparison between the two cutoffs and entropy margins in Theorem S16. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- Powers of ℓ grow at most as exp((ℓ−336)/2) after normalization
at the endpoint. This avoids estimating the derivative of a logarithm. -/
private theorem monomial {ℓ c : ℝ} (n : ℕ) (degree : (n:ℝ) ≤ 168) (hℓ : 336 ≤ ℓ)
    (base : c*336^n ≤ Real.exp 168) : c*ℓ^n ≤ Real.exp (ℓ/2) := by
  let a := (ℓ-336)/336
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have r : ℓ/336 ≤ Real.exp a := by
    calc
      _ = a+1 := by dsimp [a]; ring
      _ ≤ _ := Real.add_one_le_exp a
  have gr := pow_le_pow_left₀ (by positivity : 0 ≤ ℓ/336) r n
  rw [←Real.exp_nat_mul] at gr
  have growth : (ℓ/336)^n ≤ Real.exp ((ℓ-336)/2) := by
    apply gr.trans (Real.exp_le_exp.mpr ?_)
    have h := mul_le_mul_of_nonneg_right degree ha
    dsimp only [a] at h ⊢
    linarith only [h]
  calc
    c*ℓ^n = (c*336^n)*(ℓ/336)^n := by rw [div_pow]; field_simp
    _ ≤ Real.exp 168 * Real.exp ((ℓ-336)/2) :=
      mul_le_mul base growth (pow_nonneg (by positivity) _) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

private theorem exp168 : (2.718:ℝ)^168 ≤ Real.exp 168 := by
  have h := pow_le_pow_left₀ (by norm_num : 0≤(2.718:ℝ))
    (show 2.718 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 168
  rw [←Real.exp_nat_mul] at h
  simpa only [mul_one,Nat.cast_ofNat] using h

/-- Comparison with the exponential at the true endpoint ℓ=336. -/
theorem wide_sqrt_dominates_log {p : ℝ} (hp : 0 < p) (big : 336 ≤ Real.log p) :
    (Real.log p)^20 ≤ Real.sqrt p := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, mul_one_div]
  simpa only [one_mul] using monomial (c:=1) 20 (by norm_num) big
    ((by norm_num : (1:ℝ)*336^20 ≤ 2.718^168).trans exp168)





















end Nonadditivity.DeterministicCatalogue

end

/-! Numerical margins in the finite heterogeneous trial at the S16 width.
The logarithms of probabilities in exponents are natural. The rate, word
entropy, memory information, and row penalties in the conclusions are in bits. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

variable {p m : ℕ} [Fact p.Prime]

private theorem inverse_bounds (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    (width : 2*sharpHalfWidth p ≤ m) :
    let v := Q.L⁻¹
    1/Real.sqrt (p:ℝ) ≤ v^4 ∧ 1/Real.sqrt (m:ℝ) ≤ v^4 ∧
    sharpShortfall p ≤ v^4 ∧ ((10^6*Q.L)^4)⁻¹ ≤ v^4 := by
  intro v
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 1 ≤ Q.L := by linarith only [big]
  have bigp : 336 ≤ Real.log (p:ℝ) := Q.L_eq ▸ big
  have scale := wide_sqrt_dominates_log hp bigp
  rw [←Q.L_eq] at scale
  have base := (pow_le_pow_right₀ lp (by decide : 4≤20)).trans scale
  have inv : 1/Real.sqrt (p:ℝ) ≤ v^4 := by
    rw [one_div,show v^4=(Q.L^4)⁻¹ by simp [v]]
    exact inv_anti₀ (pow_pos (by linarith) _) base
  have pm := (wide_width_scale bigp width).2.1
  refine ⟨inv, (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp)
    (Real.sqrt_le_sqrt (by exact_mod_cast pm))).trans inv, ?_, ?_⟩
  · apply le_trans _ inv
    rw [sharpShortfall,one_div,←Q.L_eq]
    exact inv_anti₀ (Real.sqrt_pos.mpr hp) (le_mul_of_one_le_right (Real.sqrt_nonneg _)
      (one_le_pow₀ (show (1:ℝ) ≤ 10^6*Q.L by linarith only [lp])))
  · rw [show v^4=(Q.L^4)⁻¹ by simp [v]]
    exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) (by linarith only [lp]) _)





end Nonadditivity.DeterministicCatalogue

end

/-! Numerical margins in the finite heterogeneous trial at the S16 width.
The logarithms of probabilities in exponents are natural. The rate, word
entropy, memory information, and row penalties in the conclusions are in bits. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

variable {p m : ℕ} [Fact p.Prime]

theorem solution (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    (width : 2*sharpHalfWidth p ≤ m) :
    let t := 15/Q.L
    let r := 1/Real.sqrt (m:ℝ)
    let θ := (1-Q.l)*t
    let x := ((10^6*Q.L)^4)⁻¹
    let W := Q.theta/Real.log 2
    let ellB := Q.L/Real.log 2
    let s := sharpShortfall p
    0.47 < (1-t)*(1-Q.l-r) ∧
    5.40 ≤ θ*(W-2*x)-r*ellB ∧
    0 < θ-t*r ∧
    (11.68*θ^2+s+2*θ*x+(ellB+t*W)*r)/(θ-t*r) ≤ 6*t ∧
    Real.logb 2 2.03 + r*ellB+2*s ≤ 1.03 ∧
    1.07*t*W*((1-(2:ℝ)^(-6*t)+27/10^6+5/Real.sqrt p)/2) ≤ 0.985 := by
  intro t r θ x W ellB s
  let v := Q.L⁻¹
  have lp : 0 < Q.L := by linarith only [big]
  have vp : 0 < v := inv_pos.mpr lp
  have tiny : v ≤ 1/336 := by
    dsimp [v]; rw [inv_le_comm₀ lp (by norm_num)]; norm_num; linarith only [big]
  have one : v ≤ 1 := by linarith
  have shrink {a b : ℕ} (h : a≤b) : v^b ≤ v^a := pow_le_pow_of_le_one vp.le one h
  have v4 := (shrink (by decide : 1≤4)).trans_eq (pow_one _)
  have v2 := (shrink (by decide : 1≤2)).trans_eq (pow_one _)
  obtain ⟨rp,rm,sp,xp⟩ := inverse_bounds Q big width
  change 1 / Real.sqrt p ≤ v^4 at rp
  change r ≤ v^4 at rm
  change s ≤ v^4 at sp
  change x ≤ v^4 at xp
  have r0 : 0 ≤ r := by dsimp [r]; positivity
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  have lo := (SMContactRates.retention_half (p:=p) (Fact.out : p.Prime).one_lt)
  dsimp only at lo
  rw [←Q.root_eq,←Q.l_eq] at lo
  have hh := QualitativeParameters.retention_current Q big
  have half : 1-Q.l ≤ 0.5 := by linarith only [lo]
  have tl : t*Q.L = 15 := div_mul_cancel₀ 15 lp.ne'
  have tv : t = 15*v := by rfl
  have tp : 0 < t := div_pos (by norm_num) lp
  have ts : t ≤ 15/336 := by rw [tv]; linarith only [tiny]
  have θlo : 0.4999*t ≤ θ := mul_le_mul_of_nonneg_right hh tp.le
  have θhi : θ ≤ 0.5*t := mul_le_mul_of_nonneg_right half tp.le
  have θp : 0 ≤ θ := (by positivity : (0:ℝ)≤0.4999*t).trans θlo
  let L₂ := Real.log 2
  have l2lo : 0.69 < L₂ := by dsimp [L₂]; linarith only [Real.log_two_gt_d9]
  have l2hi : L₂ < 0.6932 := by dsimp [L₂]; linarith only [Real.log_two_lt_d9]
  have l2p : 0 < L₂ := by linarith
  have ell : 0 ≤ ellB := div_nonneg lp.le l2p.le
  have win : 0 ≤ W := div_nonneg (by linarith only [lp,Q.rate]) l2p.le
  have Wle : W ≤ ellB := by
    apply div_le_div_of_nonneg_right _ l2p.le
    rw [Q.theta_eq,Q.L_eq]
    have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
    have k1 : 1 ≤ Q.root := by rw [Q.root_eq]; exact_mod_cast Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
    exact Real.log_le_log (div_pos pp Q.root_pos) (div_le_self pp.le k1)
  have unit : v*Q.L = 1 := inv_mul_cancel₀ lp.ne'
  have rL : r*Q.L ≤ v^3 := by
    calc
      _ ≤ v^4*Q.L := mul_le_mul_of_nonneg_right rm lp.le
      _ = v^3 := by calc
        _ = v^3*(v*Q.L) := by ring
        _ = _ := by rw [unit,mul_one]
  have rB : r*ellB ≤ 2*v^3 := by
    change r*(Q.L/L₂) ≤ _
    rw [← mul_div_assoc,div_le_iff₀ l2p]
    nlinarith only [rL,mul_nonneg (by positivity : 0 ≤ v^3) (show 0 ≤ 2*L₂-1 by linarith)]
  have sumR : (ellB+t*W)*r ≤ 4*v^3 := by
    have tw := (mul_le_mul_of_nonneg_right (show t≤1 by linarith) win).trans_eq (one_mul _)
    nlinarith only [rB,mul_le_mul_of_nonneg_right (tw.trans Wle) r0]
  have prodθ : 3.74925/L₂ ≤ θ*W := by
    change 3.74925/L₂ ≤ θ*(Q.theta/L₂)
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right l2p]
    have rate := mul_le_mul θlo Q.rate (by linarith : 0 ≤ Q.L/2) θp
    nlinarith only [rate,tl]
  have den : 0.499*t < θ-t*r := by
    have vv := mul_le_mul tiny tiny vp.le (by norm_num)
    have rb := rm.trans (shrink (by decide : 2≤4))
    nlinarith only [θlo,tp,mul_lt_mul_of_pos_left (show r < 0.0008 by nlinarith only [vv, rb]) tp]
  have costX : 2*θ*x ≤ 2*v^3 := by
    have oneθ : θ ≤ 1 := by linarith only [θhi,ts]
    nlinarith only [mul_le_mul_of_nonneg_right oneθ x0,xp.trans (shrink (by decide : 3≤4))]
  have normθ := pow_le_pow_left₀ θp θhi 2
  have origin : 0.47 < (1-t)*(1-Q.l-r) := by
    have a : 0.496 ≤ 1-Q.l-r := by linarith only [hh,(rm.trans v4).trans tiny]
    have q := mul_le_mul (b:=1-t) (d:=1-Q.l-r) (show 0.954≤1-t by linarith) a
      (by norm_num : (0:ℝ)≤0.496) (by linarith : 0 ≤ 1-t)
    linarith only [q]
  refine ⟨origin, ?_, lt_trans (by positivity) den, (div_le_iff₀ (lt_trans (by positivity) den)).mpr ?_,
    ?_, ?_⟩
  · have base : 5.408 ≤ 3.74925/L₂ := (le_div_iff₀ l2p).mpr (by linarith only [l2hi])
    have vv := mul_le_mul tiny tiny vp.le (by norm_num)
    nlinarith only [base.trans prodθ,costX,rB,shrink (by decide : 2≤3),vv]
  · have small := sp.trans (shrink (by decide : 3≤4))
    have d := mul_le_mul_of_nonneg_left den.le (show 0≤6*t by positivity)
    have cubic := mul_le_mul_of_nonneg_right tiny (sq_nonneg v)
    rw [tv] at normθ d sumR ⊢
    nlinarith only [d,normθ,small,costX,sumR,cubic,sq_nonneg v]
  · have logbound : Real.logb 2 2.03 ≤ 1.022 := by
      rw [Real.logb,show (2.03:ℝ)=2*1.015 by norm_num,Real.log_mul (by norm_num) (by norm_num),
        div_le_iff₀ (Real.log_pos one_lt_two)]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.015),Real.log_two_gt_d9]
    have vv := mul_le_mul tiny tiny vp.le (by norm_num)
    nlinarith only [logbound,rB,shrink (by decide : 2≤3),sp.trans (shrink (by decide : 2≤4)),vv]
  · have vv := mul_le_mul tiny tiny vp.le (by norm_num)
    have vsmall : v^2 ≤ 0.00001 := by nlinarith only [vv]
    have vfour := mul_le_mul vsmall vsmall (sq_nonneg v) (by norm_num)
    have Wcurrent := div_le_div_of_nonneg_right (QualitativeParameters.theta_current Q big) l2p.le
    have factor := mul_le_mul_of_nonneg_left Wcurrent tp.le
    have scale : t*W ≤ 0.501*15/Real.log 2 := factor.trans_eq (by
      dsimp only [L₂]; rw [←mul_div_assoc]; congr 1; linarith only [tl])
    have bound := query_rejection_cost ts (mul_nonneg tp.le win) scale
      (e:=27/10^6+5/Real.sqrt p) (by
        nlinarith only [rp,vfour,show 5/Real.sqrt (p:ℝ)=5*(1/Real.sqrt p) by ring])
    convert bound using 1
    ring
