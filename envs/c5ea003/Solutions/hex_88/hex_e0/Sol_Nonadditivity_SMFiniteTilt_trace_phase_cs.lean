-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.trace_phase_cs
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:26:09.111179+00:00
-- url     : https://prove2.me/submissions/913d9986-0143-4168-8099-e9612fbfc66b

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_68.hex_b4.Def_CapacityGap_SMFiniteTiltMatrix

/-! Hilbert--Schmidt estimates used to interpolate displaced output states. -/

noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Finset Matrix WithLp
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ



omit [DecidableEq d] in
private theorem hs_inner (A B : Mat) : ⟪Nonadditivity.SMFiniteTilt.hsVec A,Nonadditivity.SMFiniteTilt.hsVec B⟫_ℂ = (Aᴴ * B).trace := by
  unfold Nonadditivity.SMFiniteTilt.hsVec
  rw [EuclideanSpace.inner_toLp_toLp, ← Flagged.bell_overlap]
  simp [dotProduct,mul_comm]

omit [DecidableEq d] in
private theorem hs_sq (A : Mat) : ‖Nonadditivity.SMFiniteTilt.hsVec A‖^2 = (Aᴴ * A).trace.re := by
  rw [@norm_sq_eq_re_inner ℂ, hs_inner]
  rfl





end Nonadditivity.SMFiniteTilt

end

/-! Hilbert--Schmidt estimates used to interpolate displaced output states. -/


open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Finset Matrix WithLp
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

theorem solution (X R D : Mat) (hX : X.PosSemidef) (hR : R.PosSemidef) :
    ‖(X*D*R*D).trace‖ ≤
      ((X*D*R*Dᴴ).trace.re + (X*Dᴴ*R*D).trace.re)/2 := by
  let T := CFC.sqrt X
  let S := CFC.sqrt R
  have hT : Tᴴ = T := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian.eq
  have hTT : T*T=X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hSS : S*S=R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  let A := S*Dᴴ*T
  let B := S*D*T
  have rot (M : Mat) : (T*M*T).trace = (X*M).trace := by
    rw [Matrix.trace_mul_comm (T*M),←hTT,Matrix.mul_assoc]
  have ab : (Aᴴ*B).trace = (X*D*R*D).trace := by
    change ((S*Dᴴ*T)ᴴ*(S*D*T)).trace = _
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hT,hS]
    calc
      _ = (T*(D*(S*S)*D)*T).trace := by congr 1; noncomm_ring
      _ = _ := by rw [rot,hSS]; congr 1; noncomm_ring
  have aa (E : Mat) : ((S*E*T)ᴴ*(S*E*T)).trace = (X*Eᴴ*R*E).trace := by
    simp only [Matrix.conjTranspose_mul,hT,hS]
    calc
      _ = (T*(Eᴴ*(S*S)*E)*T).trace := by congr 1; noncomm_ring
      _ = _ := by rw [rot,hSS]; congr 1; noncomm_ring
  have h := norm_inner_le_norm (𝕜 := ℂ) (Nonadditivity.SMFiniteTilt.hsVec A) (Nonadditivity.SMFiniteTilt.hsVec B)
  rw [hs_inner,ab] at h
  have turnA : ‖Nonadditivity.SMFiniteTilt.hsVec A‖^2 = (X*D*R*Dᴴ).trace.re := by
    rw [hs_sq,show (Aᴴ*A).trace = _ from aa Dᴴ,Matrix.conjTranspose_conjTranspose]
  have turnB : ‖Nonadditivity.SMFiniteTilt.hsVec B‖^2 = (X*Dᴴ*R*D).trace.re := by rw [hs_sq,show (Bᴴ*B).trace = _ from aa D]
  nlinarith only [h,turnA,turnB,sq_nonneg (‖Nonadditivity.SMFiniteTilt.hsVec A‖-‖Nonadditivity.SMFiniteTilt.hsVec B‖)]
