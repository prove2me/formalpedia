-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.trace_boundary
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:26:51.041126+00:00
-- url     : https://prove2.me/submissions/409b8801-15ce-4deb-95a0-e980cb6f4760

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_7c.hex_21.Def_CapacityGap_SMFiniteTiltBoundary
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_cf.hex_5e.Thm_Nonadditivity_SMFiniteTilt_spectral_mass
import Theorems.hex_88.hex_e0.Thm_Nonadditivity_SMFiniteTilt_trace_phase_cs
import Theorems.hex_b9.hex_9d.Thm_Nonadditivity_SMFiniteTilt_weighted_phase_bound

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Concrete finite-dimensional channels

Channels are finite rectangular Kraus families satisfying the actual matrix
completeness equation. Positivity, trace preservation, ancilla positivity,
composition, tensor products and conjugate channels are proved from that data.
No abstract channel-property hypotheses are used to establish these facts.
-/

noncomputable section

namespace Nonadditivity.Channels

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix
open Nonadditivity.Entropy

variable {ι ο κ μ ν η : Type*}



namespace KrausChannel

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]












































































end KrausChannel

section Operations

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

namespace KrausChannel

















end KrausChannel
end Operations

end Nonadditivity.Channels

end

/-! # The common classical law for conditional collision scores

For positive `X`, the pointwise weights are Hilbert–Schmidt overlaps with
unitary translates of `X`. The same weights work for every coordinate
subgroup, including subgroups related by successive mask enlargements. -/

noncomputable section
namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]







/-- Scalar phases cancel in conjugation by a projective representation. -/
theorem translate_add {G : Type*} [Add G] (U : G → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (y z : G) (X : Matrix d d ℂ) : translate U y (translate U z X) = translate U (y+z) X := by
  obtain ⟨c,hc,hm⟩ := hmul y z
  have eq : translate U y (translate U z X) =
      ((U y : Matrix d d ℂ)*(U z : Matrix d d ℂ)) * X *
      ((U y : Matrix d d ℂ)*(U z : Matrix d d ℂ))ᴴ := by
    simp only [translate, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [eq,hm]
  simp [translate, Matrix.conjTranspose_smul, smul_smul, mul_comm ((starRingEnd ℂ) c) c, Complex.mul_conj, hc]



variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p









end Nonadditivity.Collision

namespace Nonadditivity.Collision



variable {m : ℕ} {Y : Type*} [Fintype Y]





end Nonadditivity.Collision

namespace Nonadditivity.Collision
open scoped Matrix ComplexOrder

section MatrixSprinkling
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
open Channels




end MatrixSprinkling

end Nonadditivity.Collision

namespace Nonadditivity.Collision
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator



















end Nonadditivity.Collision

namespace Nonadditivity.Collision



variable {d : Type*} [Fintype d]









end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder
variable {d G : Type*} [Fintype d] [DecidableEq d] [Fintype G] [AddCommGroup G]







variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p






end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator





variable {d : Type*} [Fintype d] [DecidableEq d]


















end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator













end Nonadditivity.Collision

end

/-! Endpoint norms of the analytic family for the fixed-mask collision gain. -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Collision Channels Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder



private theorem norm_flow (z : ℂ) (x : ℝ) :
    ‖diagFlow z x‖ = (Real.sqrt x)⁻¹ * Real.exp (z.re*(Real.log x/2)) := by
  rw [diagFlow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem right_flow {z : ℂ} (hz : z.re=1) (x : ℝ) : ‖diagFlow z x‖ ≤ 1 := by
  rw [norm_flow,hz,one_mul,Real.exp_half]
  rcases le_or_gt x 0 with h | h
  · simp [Real.sqrt_eq_zero_of_nonpos h]
  · rw [Real.exp_log h, inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne']

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem left_average {G : Type*} [Fintype G] [AddCommGroup G]
    (U : G → unitary (Matrix d d ℂ))
    (act : ∀ y z X, translate U y (translate U z X)=translate U (y+z) X)
    (ρ : Matrix d d ℂ) (b : d → ℝ) (hb : ∀ i, 0 ≤ b i) (mass : ∑ i,b i=1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ)))
    (f : ℝ → ℂ) (radius : ∀ x, 0<x → ‖f x‖^2 = x⁻¹) :
    let F := Matrix.diagonal (fun i => f (b i))
    (Fintype.card G:ℝ)⁻¹ * ∑ y, (ρ*F*translate U y ρ*Fᴴ).trace.re = 1 := by
  intro F
  let q := (Fintype.card G:ℝ)⁻¹
  have orbit : ((q:ℂ) • ∑ y, translate U y ρ) = Matrix.diagonal (fun i => (b i:ℂ)) := by
    simpa [q,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,translate,Finset.smul_sum] using href
  let support (x : ℝ) : ℝ := if x=0 then 0 else 1
  have localEq (i : d) : f (b i)*(b i:ℂ)*star (f (b i)) = (support (b i):ℂ) := by
    by_cases h : b i=0
    · simp [h,support]
    · rw [show f (b i)*(b i:ℂ)*star (f (b i)) = (b i:ℂ)*(f (b i)*star (f (b i))) by ring]
      rw [show f (b i)*star (f (b i)) = (Complex.normSq (f (b i)):ℂ) from Complex.mul_conj _,
        Complex.normSq_eq_norm_sq,radius _ (lt_of_le_of_ne (hb i) (Ne.symm h))]
      simp [support,h]
  have traceEq : (ρ*F*Matrix.diagonal (fun i => (b i:ℂ))*Fᴴ).trace =
      ∑ i, ρ i i*(support (b i):ℂ) := by
    simp only [F,Matrix.diagonal_conjTranspose,Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal]
    apply sum_congr rfl
    intro i _
    change ρ i i*f (b i)*(b i:ℂ)*star (f (b i)) = _
    rw [←localEq i]
    ring
  have finalSum : (∑ i, (b i:ℂ)*(support (b i):ℂ))=1 := by
    have each (i) : (b i:ℂ)*(support (b i):ℂ)=(b i:ℂ) := by by_cases h : b i=0 <;> simp [support,h]
    simp only [each,←Complex.ofReal_sum,mass,Complex.ofReal_one]
  calc
    _ = (ρ*F*((q:ℂ) • ∑ y,translate U y ρ)*Fᴴ).trace.re := by
      simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_smul,
        Matrix.trace_sum,smul_eq_mul,Complex.re_ofReal_mul, Complex.re_sum,q]
    _ = 1 := by rw [orbit,traceEq,spectral_mass U act ρ b href support, finalSum, Complex.one_re]





end Nonadditivity.SMFiniteTilt

end

/-! Endpoint norms of the analytic family for the fixed-mask collision gain. -/

open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Collision Channels Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder







variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c=1 ∧
      (U y : Matrix d d ℂ)*(U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ) (hb : ∀ i, 0 ≤ b i)
    (mass : ∑ i, b i=1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ)))
    (K η : ℝ) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1) :
    let D (z : ℂ) := Matrix.diagonal (fun i => diagFlow z (b i))
    let q := (Fintype.card (Fin m → ZMod p):ℝ)⁻¹
    let F (z : ℂ) := ∑ y, (q:ℂ)*Complex.exp (z*((Real.log (phaseWeight p η K y)):ℂ))*
      (ρ*D z*translate U y ρ*D z).trace
    let A := ∑ t, Tilt.maskMass η t*(K⁻¹^(trueSites t).card * maskScore U ρ (trueSites t))
    (∀ z : ℂ, z.re=0 → ‖F z‖ ≤ 1) ∧ (∀ z : ℂ, z.re=1 → ‖F z‖ ≤ A) := by
  intro D q F A
  let w := phaseWeight (m:=m) p η K
  let R y := translate U y ρ
  have posw (y) : 0 < w y := by
    apply prod_pos
    intro i _
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hη') (mul_nonneg hη.le (by split <;> positivity))
  have qp : 0 ≤ q := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hR (y) : (R y).PosSemidef := hρ.mul_mul_conjTranspose_same (U y : Matrix d d ℂ)
  let V (z : ℂ) (y) := (ρ*D z*R y*(D z)ᴴ).trace.re
  let W (z : ℂ) (y) := (ρ*(D z)ᴴ*R y*D z).trace.re
  have both (z : ℂ) (a : (Fin m → ZMod p) → ℝ) {bound : ℝ}
      (weight : ∀ y, ‖Complex.exp (z*((Real.log (w y)):ℂ))‖ = a y)
      (v : q*∑ y, a y*V z y ≤ bound) (v' : q*∑ y, a y*W z y ≤ bound) : ‖F z‖ ≤ bound := by
    have each (y) : ‖(q:ℂ)*Complex.exp (z*((Real.log (w y)):ℂ))*
        (ρ*D z*R y*D z).trace‖ ≤ (q*(a y*V z y)+q*(a y*W z y))/2 := by
      simp only [norm_mul,weight,Complex.norm_real,Real.norm_of_nonneg qp]
      have scaled := mul_le_mul_of_nonneg_left (trace_phase_cs ρ (R y) (D z) hρ (hR y))
        (mul_nonneg qp (show 0 ≤ a y by rw [←weight y]; exact norm_nonneg _))
      change q * a y * _ ≤ q*a y*((V z y+W z y)/2) at scaled
      linarith only [scaled]
    apply (norm_sum_le _ _).trans
    refine (sum_le_sum (s:=univ) (fun y _ => each y)).trans ?_
    rw [←sum_div,sum_add_distrib,←mul_sum,←mul_sum]
    linarith only [v,v']
  have con (z : ℂ) : (D z)ᴴ = Matrix.diagonal (fun i => star (diagFlow z (b i))) :=
    Matrix.diagonal_conjTranspose _
  constructor
  · intro z hz
    have normLeft (x : ℝ) (hx : 0 < x) : ‖diagFlow z x‖^2 = x⁻¹ := by
      rw [norm_flow,hz,zero_mul,Real.exp_zero,mul_one,inv_pow,Real.sq_sqrt hx.le]
    have v := left_average U (translate_add U hmul) ρ b hb mass href (diagFlow z) normLeft
    have v' := left_average U (translate_add U hmul) ρ b hb mass href (fun x => star (diagFlow z x))
      (fun x hx => by simpa only [norm_star] using normLeft x hx)
    apply both z (fun _ => 1)
    · intro y
      rw [Complex.norm_exp,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,mul_zero,sub_zero,hz,zero_mul,Real.exp_zero]
    · simpa only [one_mul,V,D,q,R] using v.le
    · simp only [one_mul,W,←con,Matrix.conjTranspose_conjTranspose] at v' ⊢
      exact v'.le
  · intro z hz
    have v := weighted_phase_bound U hmul ρ hρ b href K η hK hη hη' (diagFlow z) (right_flow hz)
    have v' := weighted_phase_bound U hmul ρ hρ b href K η hK hη hη' (fun x => star (diagFlow z x))
      (fun x => by simpa only [norm_star] using right_flow hz x)
    apply both z w
    · intro y
      rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hz,one_mul,
        Real.exp_log (posw y)]
    · exact v
    · simp only [W,←con,Matrix.conjTranspose_conjTranspose] at v' ⊢
      exact v'
