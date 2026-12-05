-- Prove2me | solution 1 for Nonadditivity.SMFiniteShift.four_boundary
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:40.541907+00:00
-- url     : https://prove2.me/submissions/b7ba9dc8-b8c2-4474-89e1-d170dfe3f4d7

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_a2.hex_1d.Def_CapacityGap_SMFiniteShiftStrip
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Theorems.hex_02.hex_f5.Thm_Nonadditivity_SMFiniteTilt_log_gain_of_boundary

/-! A trace derivative at the left edge of a four-factor analytic strip. -/

open Nonadditivity
open Nonadditivity.SMFiniteShift
open Finset
open scoped Matrix

variable {d I : Type*} [Fintype d] [Fintype I]
local notation "Mat" => Matrix d d ℂ

theorem solution (X₁ X₂ X₃ X₄ : I → Mat) (s₁ s₂ s₃ s₄ : I → ℝ)
    {gain : ℝ} (pos : 0 < gain)
    (normalized : ((∑ i,X₁ i)*(∑ i,X₂ i)*(∑ i,X₃ i)*(∑ i,X₄ i)).trace=1)
    (left : ∀ z : ℂ, z.re=0 →
      ‖(flow X₁ s₁ z*flow X₂ s₂ z*flow X₃ s₃ z*flow X₄ s₄ z).trace‖ ≤ 1)
    (right : ∀ z : ℂ, z.re=1 →
      ‖(flow X₁ s₁ z*flow X₂ s₂ z*flow X₃ s₃ z*flow X₄ s₄ z).trace‖ ≤ gain) :
    let Y := fun (X : I → Mat) => ∑ i, X i
    let T := fun (X : I → Mat) (s : I → ℝ) => ∑ i, (s i:ℂ) • X i
    (T X₁ s₁*Y X₂*Y X₃*Y X₄ + Y X₁*T X₂ s₂*Y X₃*Y X₄ +
        Y X₁*Y X₂*T X₃ s₃*Y X₄ + Y X₁*Y X₂*Y X₃*T X₄ s₄).trace.re ≤ Real.log gain := by
  intro Y T
  let C (u : I×I×I×I) := (X₁ u.2.2.2*X₂ u.2.2.1*X₃ u.2.1*X₄ u.1).trace
  let e (u : I×I×I×I) := s₁ u.2.2.2+s₂ u.2.2.1+s₃ u.2.1+s₄ u.1
  have expand (v₁ v₂ v₃ v₄ : I → ℂ) :
      (∑ u : I×I×I×I, C u*(v₁ u.2.2.2*v₂ u.2.2.1*v₃ u.2.1*v₄ u.1)) =
      ((∑ i, v₁ i • X₁ i)*(∑ i,v₂ i • X₂ i)*(∑ i,v₃ i • X₃ i)*(∑ i,v₄ i • X₄ i)).trace := by
    simp only [Fintype.sum_prod_type, C, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum, Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by ring
  have power (z : ℂ) :
      (∑ u, C u*Complex.exp (z*(e u:ℂ))) =
      (flow X₁ s₁ z*flow X₂ s₂ z*flow X₃ s₃ z*flow X₄ s₄ z).trace := by
    simpa only [flow,e,Complex.ofReal_add,mul_add,Complex.exp_add] using
      expand (fun i => Complex.exp (z*(s₁ i:ℂ))) (fun i => Complex.exp (z*(s₂ i:ℂ)))
        (fun i => Complex.exp (z*(s₃ i:ℂ))) (fun i => Complex.exp (z*(s₄ i:ℂ)))
  have zero : ∑ u, C u=1 := by
    simpa only [mul_one,one_smul] using (expand (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)).trans (by simpa using normalized)
  have cut := SMFiniteTilt.log_gain_of_boundary C e zero pos
    (fun z hz => by rw [power]; exact left z hz) (fun z hz => by rw [power]; exact right z hz)
  have t₁ := expand (fun i => (s₁ i:ℂ)) (fun _ => 1) (fun _ => 1) (fun _ => 1)
  have t₂ := expand (fun _ => 1) (fun i => (s₂ i:ℂ)) (fun _ => 1) (fun _ => 1)
  have t₃ := expand (fun _ => 1) (fun _ => 1) (fun i => (s₃ i:ℂ)) (fun _ => 1)
  have t₄ := expand (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun i => (s₄ i:ℂ))
  simp only [one_smul,one_mul,mul_one] at t₁ t₂ t₃ t₄
  simpa only [Y,T,Matrix.trace_add,←t₁,←t₂,←t₃,←t₄,e,Complex.ofReal_add,
    mul_add,sum_add_distrib] using cut
