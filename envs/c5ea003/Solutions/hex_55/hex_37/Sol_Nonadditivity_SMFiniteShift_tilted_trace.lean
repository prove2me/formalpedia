-- Prove2me | solution 1 for Nonadditivity.SMFiniteShift.tilted_trace
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:45:58.225305+00:00
-- url     : https://prove2.me/submissions/226b7e7b-cc8e-4c80-899d-1bba2b42d97c

import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic
import Theorems.hex_c6.hex_80.Thm_Nonadditivity_SMFiniteShift_four_boundary
import Theorems.hex_72.hex_59.Thm_Nonadditivity_SMFiniteShift_right_boundary_hs
import Theorems.hex_0f.hex_1a.Thm_Nonadditivity_SMFiniteShift_support
import Theorems.hex_4c.hex_98.Thm_QIT_traceNorm_variational_contraction_abs_trace_le

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]










theorem spectral_weights (a : DensityMatrix d) : spectral (basis a) a.weights = a.matrix :=
  a.positive.isHermitian.spectral_theorem.symm

theorem spectral_psd (U : unitary (Mat d)) (f : d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (spectral U f).PosSemidef := by
  unfold spectral
  rw [Unitary.conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ) ≤ (f i : ℂ)
  exact_mod_cast hf i

theorem root_psd (a : DensityMatrix d) : (root a).PosSemidef :=
  spectral_psd _ _ (fun _ => Real.sqrt_nonneg _)

theorem root_sq (a : DensityMatrix d) : root a * root a = a.matrix := by
  unfold root spectral
  rw [← map_mul, Matrix.diagonal_mul_diagonal, ← spectral_weights a]
  apply congrArg (Unitary.conjStarAlgAut ℂ _ _)
  congr 1
  funext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (a.weights_nonneg i)]
















































end Nonadditivity.Affinity

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/












/-!
# Trace distance

The trace norm (Schatten 1-norm) ‖M‖₁ = Tr √(Mᴴ M), trace distance,
and normalized trace distance API for finite-dimensional matrices and density
states. The source gate is registered under
`m5-trace-norm-definition-and-singular-values` and
`m5-trace-distance-definition-and-bounds`.

This module intentionally records only locally provable facts. Spectral trace
norm formulas, triangle inequalities, state upper bounds, and Fuchs-van de
Graaf remain downstream proof obligations.
-/


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]









/-- For a positive semidefinite matrix, the trace norm is the real trace. -/
theorem traceNorm_posSemidef_eq_trace_re
    (A : CMatrix a) (hA : A.PosSemidef) :
    traceNorm A = A.trace.re := by
  rw [traceNorm]
  have hherm : Matrix.conjTranspose A = A := hA.isHermitian.eq
  have hsqrt : psdSqrt (Matrix.conjTranspose A * A) = A := by
    rw [hherm]
    simpa [psdSqrt, sq] using (CFC.sqrt_sq A hA.nonneg)
  rw [hsqrt]





























namespace State





















end State

end

end QIT



/-! Spectral multipliers and boundary phases for the tilted query test. -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]







theorem spec_smul (U : unitary (Mat d)) (c : ℂ) (f : d → ℂ) :
    c • spec U f = spec U (fun i => c*f i) := by
  rw [spec, ←map_smul, ←Matrix.diagonal_smul]
  rfl





theorem sum_terms (U : unitary (Mat d)) (b f : d → ℂ) :
    ∑ i, f i • terms U b i = spec U (fun i => f i*b i) := by
  simp only [terms, smul_smul, spec, ←map_smul, ←map_sum]
  congr 1
  ext j k : 1
  by_cases jk : j = k
  · subst k
    simp [Matrix.sum_apply,Matrix.smul_apply,mul_ite]
  · simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne _ jk]

theorem sum_terms_one (U : unitary (Mat d)) (b : d → ℂ) :
    ∑ i, terms U b i = spec U b := by
  simpa only [one_smul,one_mul] using sum_terms U b (fun _ => 1)

theorem flow_terms (U : unitary (Mat d)) (b : d → ℂ) (s : d → ℝ) (z : ℂ) :
    flow (terms U b) s z = spec U (fun i => Complex.exp (z*(s i:ℂ))*b i) := sum_terms U b _



/-- At either boundary the radial and phase parts factor in either order. -/
theorem flow_factor (U : unitary (Mat d)) (b : d → ℝ) (s : d → ℝ) (z : ℂ) :
    let R := spectral U (fun i => b i*Real.exp (z.re*s i))
    let V := (phase U s z : Mat d)
    flow (terms U (fun i => (b i:ℂ))) s z = R*V ∧ R*V=V*R := by
  intro R V
  have phi (i : d) : Complex.exp (z*(s i:ℂ)) =
      (Real.exp (z.re*s i):ℂ) * Complex.exp ((z.im*s i:ℝ)*Complex.I) := by
    rw [Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  change _ = spec U _*spec U _ ∧ spec U _*spec U _=spec U _*spec U _
  simp only [flow_terms,spec_mul,phi, Complex.ofReal_mul]
  exact ⟨congrArg (spec U) (funext fun i => by ring),congrArg (spec U) (funext fun i => by ring)⟩

/-- A product of contractions is again a contraction, in the matrix order. -/
theorem contraction_mul (X Y : Mat d) (hx : Xᴴ*X ≤ 1) (hy : Yᴴ*Y ≤ 1) :
    (X*Y)ᴴ*(X*Y) ≤ 1 := by
  have h := (Matrix.le_iff.mp hx).conjTranspose_mul_mul_same Y
  have first : (X*Y)ᴴ*(X*Y) ≤ Yᴴ*Y := by
    apply Matrix.le_iff.mpr
    simpa only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc] using h
  exact first.trans hy

/-- A normalized positive input bounds the trace of every physical contraction. -/
theorem state_trace_contraction (a : DensityMatrix d) (P : Mat d) (hP : Pᴴ*P ≤ 1) :
    ‖(a.matrix*P).trace‖ ≤ 1 := by
  simpa only [QIT.traceNorm_posSemidef_eq_trace_re _ a.positive, a.normalized,Complex.one_re] using
    QIT.traceNorm_variational_contraction_abs_trace_le a.matrix P hP

end Nonadditivity.SMFiniteShift

end

/-! Support and scalar logarithm bounds for finite binary query tests. -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]



theorem spectral_mul (U : unitary (Mat d)) (f g : d → ℝ) :
    spectral U f * spectral U g = spectral U (fun i => f i*g i) := by
  simp only [spectral,←map_mul, Matrix.diagonal_mul_diagonal,Complex.ofReal_mul]





end Nonadditivity.SMFiniteShift

end

/-! The finite entropy variational estimate for an arbitrary positive spectral multiplier. -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem on_left (U : unitary (Mat d)) (u s : d → ℝ) {z : ℂ} (hz : z.re=0) :
    flow (terms U (fun i => (u i:ℂ))) s z = spectral U u*(phase U s z : Mat d) := by
  simpa only [hz,zero_mul,Real.exp_zero,mul_one] using (flow_factor U u s z).1

private theorem radial_one {x : ℝ} (hx : 0≤x) :
    x * Real.exp (-(Real.log x)/2) = Real.sqrt x := by
  rcases hx.eq_or_lt with eq | pos
  · simp [←eq]
  rw [neg_div,Real.exp_neg,Real.exp_half,Real.exp_log pos]
  calc
    _ = (Real.sqrt x*Real.sqrt x)*(Real.sqrt x)⁻¹ := congrArg (· * (Real.sqrt x)⁻¹) (Real.mul_self_sqrt hx).symm
    _ = _ := by rw [mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr pos).ne',mul_one]

private theorem radial_two {x : ℝ} (hx : 0≤x) :
    live x * Real.exp (Real.log x/4) = Real.sqrt (Real.sqrt x) := by
  rcases hx.eq_or_lt with eq | pos
  · simp [←eq,live]
  rw [live, if_neg pos.ne',one_mul,show Real.log x/4=(Real.log x/2)/2 by ring,
    Real.exp_half,Real.exp_half,Real.exp_log pos]



end Nonadditivity.SMFiniteShift

end

/-! The finite entropy variational estimate for an arbitrary positive spectral multiplier. -/

open Nonadditivity
open Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution (a b : DensityMatrix d) {K : ℝ} (dom : a.matrix ≤ K • b.matrix)
    (U : unitary (Mat d)) (g : d → ℝ) (hg : ∀ i, 0<g i)
    (positive : 0 < (spectral U g*root b*spectral U g*root b).trace.re) :
    Real.exp (2*(a.matrix*spectral U (fun i => Real.log (g i))).trace.re-relativeEntropy a b) ≤
      (spectral U g*root b*spectral U g*root b).trace.re := by
  let V := basis a
  let W := basis b
  let mask (i : d) := live (b.weights i)
  let P := spectral W mask
  let sa (i : d) := -(Real.log (a.weights i))/2
  let sb (i : d) := Real.log (b.weights i)/4
  let sg (i : d) := Real.log (g i)
  let X := terms V (fun i => (a.weights i:ℂ))
  let Y := terms W (fun i => (mask i:ℂ))
  let Z := terms U (fun _ => (1:ℂ))
  let H := spectral U sg
  let E := spectral U g
  let budget := (E*root b*E*root b).trace.re
  have hs := support a b dom
  change a.matrix*P=a.matrix ∧ P*a.matrix=a.matrix ∧ P*P=P ∧ Pᴴ=P ∧ P≤1 at hs
  obtain ⟨aP,Pa,Psq,Ph,Ple⟩ := hs
  have sx : (∑ i,X i) = a.matrix := (sum_terms_one V _).trans (spectral_weights a)
  have sy : (∑ i,Y i) = P := sum_terms_one W _
  have sz : (∑ i,Z i) = 1 := (sum_terms_one U _).trans (spec_one U)
  have zero : ((∑ i,X i)*(∑ i,Y i)*(∑ i,Z i)*(∑ i,Y i)).trace=1 := by
    rw [sx,sy,sz,aP,Matrix.mul_one,aP,a.normalized]
  have atLeft (z : ℂ) (hz : z.re=0) :
      ‖(flow X sa z*flow Y sb z*flow Z sg z*flow Y sb z).trace‖ ≤ 1 := by
    have st : flow X sa z = a.matrix*(phase V sa z:Mat d) :=
      (on_left V a.weights sa hz).trans (by dsimp only [V]; rw [spectral_weights])
    have mid : flow Y sb z = P*(phase W sb z:Mat d) := on_left W mask sb hz
    have endp : flow Z sg z = (phase U sg z:Mat d) := by
      have he := on_left U (fun _ => 1) sg hz
      change flow Z sg z = spec U (fun _ => 1)*(phase U sg z:Mat d) at he
      rwa [spec_one,Matrix.one_mul] at he
    have unit (S : unitary (Mat d)) : (S:Mat d)ᴴ*(S:Mat d) ≤ 1 :=
      (Unitary.coe_star_mul_self S).le
    have pm : (P*(phase W sb z:Mat d))ᴴ*(P*(phase W sb z:Mat d)) ≤ 1 :=
      contraction_mul _ _ (by rw [Ph,Psq]; exact Ple) (unit _)
    have hit := state_trace_contraction a _ (contraction_mul _ _ (contraction_mul _ _
      (contraction_mul _ _ (unit (phase V sa z)) pm) (unit (phase U sg z))) pm)
    simpa only [st,mid,endp,Matrix.mul_assoc] using hit
  let T := spectral W (fun i => Real.sqrt (Real.sqrt (b.weights i)))
  let R := spectral U (fun i => Real.sqrt (g i))
  have tt : T^2 = root b := by
    rw [sq,spectral_mul]
    exact congrArg (spectral W) (funext fun i => Real.mul_self_sqrt (Real.sqrt_nonneg _))
  have rr : R^2 = E := by
    rw [sq,spectral_mul]
    exact congrArg (spectral U) (funext fun i => Real.mul_self_sqrt (hg i).le)
  have atRight (z : ℂ) (hz : z.re=1) :
      ‖(flow X sa z*flow Y sb z*flow Z sg z*flow Y sb z).trace‖ ≤ Real.sqrt budget := by
    let u := phase V sa z
    let v := phase W sb z
    let w := phase U sg z
    have rx : flow X sa z = root a*(u:Mat d) := by
      simpa only [hz,one_mul,sa,radial_one (a.weights_nonneg _)] using (flow_factor V a.weights sa z).1
    have ry := flow_factor W mask sb z
    change flow Y sb z = spectral W (fun i => mask i*Real.exp (z.re*sb i))*(v:Mat d) ∧ _ at ry
    simp only [hz,one_mul,mask,sb,radial_two (b.weights_nonneg _)] at ry
    change flow Y sb z = T*(v:Mat d) ∧ T*(v:Mat d)=(v:Mat d)*T at ry
    have rz : flow Z sg z = E*(w:Mat d) := by
      simpa only [hz,one_mul,sg,Real.exp_log (hg _)] using (flow_factor U (fun _=>1) sg z).1
    have commute : R*(w:Mat d) = (w:Mat d)*R := by
      change spec U _*spec U _ = spec U _*spec U _
      rw [spec_mul,spec_mul]
      exact congrArg (spec U) (funext fun _ => mul_comm _ _)
    have remid : E*(w:Mat d) = R*(w:Mat d)*R := by
      rw [←rr,sq,Matrix.mul_assoc]
      calc
        _ = R*((w:Mat d)*R) := congrArg (R * ·) commute
        _ = _ := (Matrix.mul_assoc _ _ _).symm
    have test := right_boundary_hs (root a) T R (root_psd a).isHermitian
      (spectral_psd W _ (fun i => Real.sqrt_nonneg _)).isHermitian
      (spectral_psd U _ (fun i => Real.sqrt_nonneg _)).isHermitian
      (by rw [sq,root_sq,a.normalized,Complex.one_re]) u v w
    rw [tt,rr] at test
    rw [rx,rz,remid]
    calc
      _ = ‖(root a*(u:Mat d)*(v:Mat d)*T*R*(w:Mat d)*R*T*(v:Mat d)).trace‖ := by
        have pair : root a*(u:Mat d)*(T*(v:Mat d)) = root a*(u:Mat d)*(v:Mat d)*T := by
          calc
            _ = (root a*(u:Mat d))*((v:Mat d)*T) := congrArg (root a*(u:Mat d) * ·) ry.2
            _ = _ := (Matrix.mul_assoc _ _ _).symm
        rw [ry.1,pair]
        simp only [Matrix.mul_assoc]
      _ ≤ _ := test
  have interp := four_boundary X Y Z Y sa sb sg sb (Real.sqrt_pos.mpr positive) zero atLeft atRight
  dsimp only at interp
  rw [sx,sy,sz] at interp
  have dx : (∑ i,(sa i:ℂ) • X i) = (-(1/2):ℂ) • (logState a * a.matrix) := by
    rw [sum_terms]
    conv_rhs => rw [←spectral_weights a,logState,spectral_mul]
    change spec V _ = (-(1/2):ℂ) • spec V _
    rw [spec_smul]
    apply congrArg (spec V)
    funext i
    dsimp only [sa,Function.comp_apply]
    push_cast
    ring
  have dy : (∑ i,(sb i:ℂ) • Y i) = (1/4:ℂ) • logState b := by
    rw [sum_terms]
    change spec W _ = (1/4:ℂ) • spec W _
    rw [spec_smul]
    apply congrArg (spec W)
    funext i
    by_cases h : b.weights i=0 <;> (simp [sb,mask,live,h,Function.comp_apply]; try ring)
  have dz : (∑ i, (sg i:ℂ) • Z i) = H := by simp only [Z,sum_terms,mul_one]; rfl
  rw [dx,dy,dz] at interp
  have rotate (M : Mat d) : (a.matrix*M*P).trace=(a.matrix*M).trace := by
    rw [Matrix.trace_mul_cycle,Pa]
  have result : -((a.matrix*logState a).trace.re)/2 + ((a.matrix*logState b).trace.re)/2 +
      (a.matrix*H).trace.re ≤ Real.log (Real.sqrt budget) := by
    have logP : logState a*a.matrix*P = logState a*a.matrix := by rw [Matrix.mul_assoc,aP]
    have negc (x : ℂ) : ((-(1/2):ℂ)*x).re = -x.re/2 := by
      rw [show (-(1/2):ℂ) = ((-(1/2):ℝ):ℂ) by norm_num,Complex.re_ofReal_mul]; ring
    have quarter (x : ℂ) : ((1/4:ℂ)*x).re=x.re/4 := by
      rw [show (1/4:ℂ) = ((1/4:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul]; ring
    simp only [Matrix.mul_one,aP,Matrix.smul_mul,Matrix.mul_smul,logP,Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul,rotate, Matrix.trace_mul_comm (logState a) a.matrix,
      Complex.add_re, negc, quarter] at interp
    linarith only [interp]
  rw [Real.log_sqrt positive.le] at result
  apply (Real.le_log_iff_exp_le positive).mp
  unfold relativeEntropy
  rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  linarith only [result]
