-- Prove2me | solution 1 for Nonadditivity.SMFiniteShift.support
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:24:55.409098+00:00
-- url     : https://prove2.me/submissions/4eecc06d-2050-4b55-9bb7-7cfc0f5f447f

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_49.hex_d6.Def_CapacityGap_SMFiniteShiftSupport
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

/-! Support and scalar logarithm bounds for finite binary query tests. -/

open Nonadditivity
open Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution (a b : DensityMatrix d) {K : ℝ} (dom : a.matrix ≤ K • b.matrix) :
    let P := spectral (basis b) (fun i => live (b.weights i))
    a.matrix*P=a.matrix ∧ P*a.matrix=a.matrix ∧ P*P=P ∧ Pᴴ=P ∧ P ≤ 1 := by
  intro P
  have ph : Pᴴ=P := (spectral_psd (basis b) _ (fun i => by simp only [live]; split <;> norm_num)).isHermitian.eq
  have sq : P*P=P := by
    dsimp only [P]; rw [spectral_mul]; congr 1; funext i; simp only [live]; split <;> norm_num
  have bp : b.matrix*P=b.matrix := by
    dsimp only [P]
    conv_lhs => rw [←spectral_weights b,spectral_mul]
    rw [←spectral_weights b]
    congr 1; funext i; by_cases h : b.weights i=0 <;> simp [live,h]
  let Q := 1-P
  have hermQ : Qᴴ=Q := by simp [Q,ph]
  have bQ : b.matrix*Q=0 := by simp [Q,Matrix.mul_sub,bp]
  have nonneg := a.positive.conjTranspose_mul_mul_same Q
  have le := (Matrix.le_iff.mp dom).conjTranspose_mul_mul_same Q
  change (Qᴴ*(K • b.matrix-a.matrix)*Q).PosSemidef at le
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,bQ,Matrix.mul_zero,smul_zero,zero_sub] at le
  have zero : Qᴴ*(a.matrix*Q)=0 := le_antisymm (neg_nonneg.mp le.nonneg)
    (by simpa only [Matrix.mul_assoc] using nonneg.nonneg)
  have hroot : (root a*Q)ᴴ*(root a*Q)=0 := by
    rw [Matrix.conjTranspose_mul,(root_psd a).isHermitian.eq,Matrix.mul_assoc,
      ←Matrix.mul_assoc (root a),root_sq,zero]
  have gate : root a*Q=0 := (CStarRing.star_mul_self_eq_zero_iff (root a*Q)).mp hroot
  have aq : a.matrix*Q=0 := by rw [←root_sq a, Matrix.mul_assoc,gate,Matrix.mul_zero]
  have ap : a.matrix*P=a.matrix := (sub_eq_zero.mp (by simpa only [Q,Matrix.mul_sub,Matrix.mul_one] using aq : a.matrix-a.matrix*P=0)).symm
  have psd := Matrix.posSemidef_conjTranspose_mul_self Q
  rw [hermQ] at psd
  have qq : Q*Q=Q := by dsimp only [Q]; noncomm_ring [sq]
  rw [qq] at psd
  exact ⟨ap,by simpa only [Matrix.conjTranspose_mul,a.positive.isHermitian.eq,ph] using congrArg Matrix.conjTranspose ap,
    sq,ph, Matrix.le_iff.mpr psd⟩
