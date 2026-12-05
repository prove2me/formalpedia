-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.current_translated_error
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:12:28.129458+00:00
-- url     : https://prove2.me/submissions/57d5f9da-7fc0-45e3-8b48-3e9aee03ecbe

import Definitions.hex_32.hex_48.Def_CapacityGap_CatalogueSharpParameters
import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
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

/-! Numerical margins in the finite heterogeneous trial at the S16 width.
The logarithms of probabilities in exponents are natural. The rate, word
entropy, memory information, and row penalties in the conclusions are in bits. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

variable {p m : ℕ} [Fact p.Prime]

theorem solution (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    {meanD old err : ℝ} (hD : meanD ≤ Q.theta/Real.log 2 + 6*(15/Q.L))
    (ho : old ≤ 13/(10^6*Q.L))
    (shift : Real.exp (-Real.log 2*meanD-2*Real.log (1+p)*old) -
      (1+2*(p:ℝ))/(p:ℝ)^2 ≤ (Q.root/p)*(1-err)) :
    err ≤ 1-(2:ℝ)^(-6*(15/Q.L))+27/10^6+5/Real.sqrt p := by
  let t := 15/Q.L
  let accept := (2:ℝ)^(-6*t)
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 < Q.L := by linarith only [big]
  have l2 := Real.log_pos one_lt_two
  have logBound : Real.log (1+(p:ℝ)) ≤ Q.L+1 := by
    calc
      _ ≤ Real.log (2*(p:ℝ)) := Real.log_le_log (by positivity) (by linarith only [p1])
      _ ≤ _ := by rw [Real.log_mul (by norm_num) pp.ne',←Q.L_eq]; linarith only [Real.log_two_lt_d9]
  have cost : 2*Real.log (1+(p:ℝ))*old ≤ 27/10^6 := by
    apply (mul_le_mul_of_nonneg_left ho (mul_nonneg (by norm_num)
      (Real.log_nonneg (by linarith only [p1])))).trans
    rw [mul_div_assoc',div_le_iff₀ (by positivity : 0 < (10^6:ℝ)*Q.L)]
    linarith only [logBound,big]
  have atMost : accept ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-6:ℝ)≤0) (div_nonneg (by norm_num) lp.le))
  have damp : accept-27/10^6 ≤ accept*Real.exp (-(27/10^6)) := by
    have z := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(27/10^6))) (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (-6*t))
    dsimp only [accept] at *
    linarith only [z,atMost]
  have expBound : Real.exp (-Q.theta)*(accept-27/10^6) ≤
      Real.exp (-Real.log 2*meanD - 2*Real.log (1+(p:ℝ))*old) := by
    apply (mul_le_mul_of_nonneg_left damp (Real.exp_pos _).le).trans
    rw [show accept = Real.exp (Real.log 2*(-6*t)) from Real.rpow_def_of_pos (by norm_num) _,
      ←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    have mean := mul_le_mul_of_nonneg_left hD l2.le
    rw [mul_add,show Real.log 2*(Q.theta/Real.log 2)=Q.theta by field_simp] at mean
    dsimp only [t]; linarith only [mean,cost,show Real.log 2 * (-6*(15/Q.L)) = -(Real.log 2*(6*(15/Q.L))) by ring]
  have ratio : Real.exp (-Q.theta)=Q.root/(p:ℝ) := by
    rw [Q.theta_eq,Real.exp_neg,Real.exp_log (div_pos pp Q.root_pos),inv_div]
  rw [ratio] at expBound
  have lower := (sub_le_sub_right expBound _).trans shift
  have rootEq : Real.sqrt p < Q.root+1 := by
    apply (Real.sqrt_lt (Nat.cast_nonneg p) (by linarith only [Q.root_pos])).mpr
    rw [Q.root_eq]; exact_mod_cast Nat.lt_succ_sqrt' p
  have ppBig : 100 ≤ (p:ℝ) := by
    rw [Q.L_eq] at big; linarith only [big,Real.log_le_sub_one_of_pos pp]
  have rootBig : 10 ≤ Real.sqrt (p:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [ppBig])
  have charge : (1+2*(p:ℝ))/(p:ℝ)^2 ≤ (Q.root/p)*(5/Real.sqrt p) := by
    have rp := Real.sqrt_pos.mpr pp
    have three : (1+2*(p:ℝ))/(p:ℝ)^2 ≤ 3/(p:ℝ) := by
      rw [div_le_div_iff₀ (pow_pos pp 2) pp]
      nlinarith only [mul_nonneg pp.le (sub_nonneg.mpr p1)]
    apply three.trans
    rw [div_mul_div_comm,div_le_div_iff₀ pp (mul_pos pp rp)]
    nlinarith only [mul_lt_mul_of_pos_left rootEq pp,
      mul_le_mul_of_nonneg_left rootBig pp.le,pp]
  apply (mul_le_mul_iff_of_pos_left (div_pos Q.root_pos pp)).mp
  change Q.root/(p:ℝ)*err ≤ Q.root/p*(1-accept+27/10^6+5/Real.sqrt p)
  nlinarith only [lower,charge]
