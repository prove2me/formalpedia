-- Prove2me | solution 1 for Nonadditivity.SMFiniteShift.effect_shift_penalty
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:46:46.578314+00:00
-- url     : https://prove2.me/submissions/cd46d66b-5f1c-49e0-8c3f-f1ccc1acf770

import Definitions.hex_84.hex_95.Def_Nonadditivity_AdjointPurity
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
import Theorems.hex_55.hex_37.Thm_Nonadditivity_SMFiniteShift_tilted_trace

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/








/-!
# Concrete state expectations and the adjoint-to-purity bridge

The norm on matrices in this file is the Euclidean operator norm. The
Hilbert--Schmidt length is defined by the actual matrix trace, independently
of the operator norm instance. The state expectation bound is proved from
positive semidefiniteness and trace normalization.
-/

noncomputable section

namespace Nonadditivity.AdjointPurity

open Nonadditivity.Entropy
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]



































end Nonadditivity.AdjointPurity

end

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





















theorem trace_mono (A : Mat d) (hA : A.PosSemidef) {B C : Mat d}
    (h : B ≤ C) : (A*B).trace.re ≤ (A*C).trace.re := by
  have htr := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg hA (Matrix.le_iff.mp h))).1
  change 0 ≤ (A*(C-B)).trace.re at htr
  simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using htr










theorem root_eq_cfc (a : DensityMatrix d) : root a = CFC.sqrt a.matrix := by
  have h := CFC.sqrt_mul_self (root a) (root_psd a).nonneg
  rw [root_sq] at h
  exact h.symm















end Nonadditivity.Affinity

end

/-! Support and scalar logarithm bounds for finite binary query tests. -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]







/-- For an effect, the logarithm of one plus c times its eigenvalue lies
above the line joining its values at zero and one. -/
theorem log_chord {x c : ℝ} (hx : 0≤x) (hx' : x≤1) (hc : 0<c) :
    x*Real.log (1+c) ≤ Real.log (1+c*x) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (x:=(1:ℝ)) (y:=1+c)
    (show 0<(1:ℝ) by norm_num) (show 0<1+c by linarith) (sub_nonneg.mpr hx') hx (sub_add_cancel _ _)
  simpa only [smul_eq_mul,Real.log_one,mul_zero,zero_add,
    show (1-x)*1+x*(1+c)=1+c*x by ring] using h

end Nonadditivity.SMFiniteShift

end

/-! The exponential cost of translating an effect, for arbitrary positive c. -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem spectral_scalar (U : unitary (Mat d)) (f : d → ℝ) (r : ℝ) :
    spectral U (fun i => r*f i) = (r:ℂ) • spectral U f := by
  simp only [spectral,Complex.ofReal_mul,←map_smul]
  congr 1
  ext i j
  by_cases h : i=j <;> simp [Matrix.diagonal,h]

private theorem spec_sub (U : unitary (Mat d)) (f g : d → ℝ) :
    spectral U (fun i => f i-g i) = spectral U f - spectral U g := by
  simp only [spectral,Complex.ofReal_sub,←map_sub]
  congr 1
  ext i j
  by_cases h : i=j <;> simp [Matrix.diagonal,h]

private theorem spec_one_add (U : unitary (Mat d)) (f : d → ℝ) :
    spectral U (fun i => 1+f i) = 1+spectral U f := by
  have eq : Matrix.diagonal (fun i => ((1+f i : ℝ):ℂ)) =
      (1 : Mat d)+Matrix.diagonal (fun i => (f i : ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.diagonal,h]
  simp only [spectral,eq,map_add,map_one]


end Nonadditivity.SMFiniteShift

end

/-! The exponential cost of translating an effect, for arbitrary positive c. -/

open Nonadditivity
open Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution {d : Type*} [Fintype d] [DecidableEq d]
    (a b : DensityMatrix d) (L : Mat d) {K : ℝ}
    (dom : a.matrix ≤ K • b.matrix) (pos : 0 ≤ L) (con : L ≤ 1) (c : ℝ) (hc : 0<c) :
    Real.exp (-relativeEntropy a b-2*(1-(a.matrix*L).trace.re)*Real.log (1+c))-
      (1+2*c)/c^2 ≤ (L*CFC.sqrt b.matrix*L*CFC.sqrt b.matrix).trace.re := by
  let hL := (Matrix.nonneg_iff_posSemidef.mp pos).isHermitian
  let U := hL.eigenvectorUnitary
  let f := hL.eigenvalues
  have fL : spectral U f = L := hL.spectral_theorem.symm
  have fp (i : d) : 0 ≤ f i := (Matrix.nonneg_iff_posSemidef.mp pos).eigenvalues_nonneg i
  have f1 (i : d) : f i ≤ 1 := by
    have h : L ≤ algebraMap ℝ (Mat d) 1 := by simpa using con
    exact (le_algebraMap_iff_spectrum_le (R:=ℝ)).mp h _ (hL.eigenvalues_mem_spectrum_real i)
  let g (i : d) := 1+c*f i
  have gp (i : d) : 0<g i := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc.le (fp i))
  let X := root b
  let B := spectral U g
  have ma : B = 1+(c:ℂ) • L := by dsimp only [B,g]; rw [spec_one_add,spectral_scalar,fL]
  let v := (a.matrix*L).trace.re
  let u := (b.matrix*L).trace.re
  let t := (L*X*L*X).trace.re
  have up : 0 ≤ u := (Complex.nonneg_iff.mp
    (AdjointPurity.trace_mul_nonneg b.positive (Matrix.nonneg_iff_posSemidef.mp pos))).1
  have ub : u ≤ 1 := by simpa [u,b.normalized] using trace_mono _ b.positive con
  have tp : 0 ≤ t := by
    have h := (root_psd b).mul_mul_conjTranspose_same L
    rw [hL.eq] at h
    exact (Complex.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg h (root_psd b))).1
  have cyc : (X*L*X).trace = (b.matrix*L).trace := by
    rw [Matrix.trace_mul_comm (X*L),←Matrix.mul_assoc,root_sq]
  have cyc' : (L*X*X).trace = (b.matrix*L).trace := by
    rw [Matrix.mul_assoc,root_sq,Matrix.trace_mul_comm]
  have expan : (B*X*B*X).trace.re = 1 + 2*c*u + c^2*t := by
    rw [ma]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
    simp only [cyc,cyc',show X*X=b.matrix from root_sq b,b.normalized,Complex.add_re,
      Complex.re_ofReal_mul,Complex.one_re]
    dsimp only [u,t]; ring
  have bp : 0 < (B*X*B*X).trace.re := by
    rw [expan]; positivity
  let C := spectral U (fun i => Real.log (g i))
  have logop : ((Real.log (1+c):ℝ):ℂ) • L ≤ C := by
    apply Matrix.le_iff.mpr
    have h := spectral_psd U (fun i => Real.log (g i) - Real.log (1+c)*f i)
      (fun i => sub_nonneg.mpr (by simpa only [g,mul_comm (Real.log _) (f i)] using log_chord (fp i) (f1 i) hc))
    rw [spec_sub,spectral_scalar,fL] at h
    exact h
  have mono := trace_mono _ a.positive logop
  change _ ≤ (a.matrix*C).trace.re at mono
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at mono
  have store := tilted_trace a b dom U g gp bp
  change Real.exp (2*(a.matrix*C).trace.re-relativeEntropy a b) ≤ (B*X*B*X).trace.re at store
  rw [expan] at store
  let z := -relativeEntropy a b-2*(1-v)*Real.log (1+c)
  have identity : Real.exp (2*Real.log (1+c)+z) = (1+c)^2*Real.exp z := by
    rw [Real.exp_add,show 2*Real.log (1+c)=Real.log (1+c)+Real.log (1+c) by ring,Real.exp_add,
      Real.exp_log (by linarith : 0<1+c),sq]
  have scaled : c^2*Real.exp z ≤ 1+2*c+c^2*t := by
    calc
      _ ≤ (1+c)^2*Real.exp z := mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
      _ = Real.exp (2*Real.log (1+c)+z) := identity.symm
      _ ≤ Real.exp (2*(a.matrix*C).trace.re-relativeEntropy a b) := by
        apply Real.exp_le_exp.mpr
        dsimp only [z,v]; linarith only [mono,mul_comm (Real.log (1+c)) (a.matrix*L).trace.re]
      _ ≤ _ := by nlinarith only [store,mul_le_mul_of_nonneg_left ub hc.le]
  rw [←root_eq_cfc b]
  change Real.exp z-(1+2*c)/c^2 ≤ t
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hc)).mp
  rw [sub_mul,div_mul_cancel₀ _ (sq_pos_of_pos hc).ne']
  nlinarith only [scaled]
