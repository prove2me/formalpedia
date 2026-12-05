-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.fixed_mask_gain
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:28:21.309244+00:00
-- url     : https://prove2.me/submissions/0bc8ad99-8f0e-4fdf-8e16-90cb01270dec

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
import Definitions.hex_b4.hex_7f.Def_CapacityGap_SMFiniteTiltFixed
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
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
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
import Theorems.hex_44.hex_50.Thm_Nonadditivity_Collision_collision_in_eigenbasis
import Theorems.hex_72.hex_30.Thm_Nonadditivity_ExteriorTwirl_conditional_map
import Theorems.hex_fd.hex_fd.Thm_Nonadditivity_SMFiniteTilt_diagonal_core_gain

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

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]










theorem spectral_weights (a : DensityMatrix d) : spectral (basis a) a.weights = a.matrix :=
  a.positive.isHermitian.spectral_theorem.symm






















































end Nonadditivity.Affinity

end

/-! Exact reduction of all masked Kraus maps to the exterior coordinates of
a fixed core, including the empty exterior. The input matrix is unrestricted. -/
noncomputable section
namespace Nonadditivity.ExteriorTwirl
open Channels
open scoped Matrix
variable {m r p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]





omit [NeZero p] in
theorem extend_add (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) (x y : Fin r → ZMod p) :
    extend S e (x+y) = extend S e x + extend S e y := by
  funext i; by_cases h : i ∈ S <;> simp [extend,h]





end Nonadditivity.ExteriorTwirl

end

/-! The finite collision gain on the actual mask channel, in bits.
Diagonalizing the reference state and restricting the twirl to the omitted
coordinates transports the diagonal estimate to an arbitrary mask. -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt

open Affinity Collision Channels Entropy NonadditiveSingleWeight Finset
open scoped Matrix MatrixOrder ComplexOrder

private theorem twirl_gain {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Mat d))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat d) * (U z : Mat d) = c • (U (y+z) : Mat d))
    (ρ : DensityMatrix d) (D K η : ℝ) (hD : 0 < D) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1) :
    let b := (KrausChannel.uniformUnitary U).output ρ
    let γ (j : Fin m) := (MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U).output ρ
    (Real.log D - b.vonNeumann)/Real.log 2 + ∑ j, gain p η K⁻¹ (collision (γ j) b) ≤
      Real.logb 2 (∑ t, Tilt.maskMass η t*(K⁻¹^(trueSites t).card*(D*maskScore U ρ.matrix (trueSites t)))) := by
  classical
  let b := (KrausChannel.uniformUnitary U).output ρ
  let V := Affinity.basis b
  let C := Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) V
  let U' (y : Fin m → ZMod p) := star V * U y * V
  let X := C.symm ρ.matrix
  have coef (y : Fin m → ZMod p) : (U' y : Matrix d d ℂ) = C.symm (U y : Matrix d d ℂ) := rfl
  have hX : X.PosSemidef := by
    change ((V : Matrix d d ℂ)ᴴ*ρ.matrix*(V : Matrix d d ℂ)).PosSemidef
    exact ρ.positive.conjTranspose_mul_mul_same _
  have mul (y z : Fin m → ZMod p) : ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U' y : Matrix d d ℂ) * (U' z : Matrix d d ℂ) = c • (U' (y+z) : Matrix d d ℂ) := by
    obtain ⟨c,hc,he⟩ := hm y z
    refine ⟨c,hc,?_⟩
    rw [coef,coef,coef,← map_mul,he,map_smul]
  have cov (g : (Fin m → ZMod p) → (Fin m → ZMod p)) :
      (KrausChannel.uniformUnitary (fun x => U' (g x))).map X =
      C.symm ((KrausChannel.uniformUnitary (fun x => U (g x))).map ρ.matrix) := by
    simp only [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,map_sum,map_smul,map_mul,coef,X,
      ← Matrix.star_eq_conjTranspose,map_star]
  have bc : C (Matrix.diagonal (fun i => (b.weights i:ℂ))) = b.matrix :=
    Affinity.spectral_weights b
  have ref : (KrausChannel.uniformUnitary U').map X = Matrix.diagonal (fun i => (b.weights i:ℂ)) := by
    have h0 := cov id
    change (KrausChannel.uniformUnitary U').map X = C.symm b.matrix at h0
    rwa [← bc,C.symm_apply_apply] at h0
  let γ (j : Fin m) := (MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U).output ρ
  have cmask (A : Finset (Fin m)) :
      (MaskAction.conditionalChannel (fun i => decide (i ∈ A)) U').map X =
      C.symm ((MaskAction.conditionalChannel (fun i => decide (i ∈ A)) U).map ρ.matrix) :=
    cov (MaskAction.erase (fun i => decide (i ∈ A)))
  have tr (A : Matrix d d ℂ) : (C.symm A).trace = A.trace := by
    change (((V : Matrix d d ℂ)ᴴ * A) * (V : Matrix d d ℂ)).trace = _
    have cancel : (V : Matrix d d ℂ)*(V : Matrix d d ℂ)ᴴ = 1 := Unitary.coe_mul_star_self V
    rw [Matrix.trace_mul_cycle,cancel,Matrix.one_mul]
  have mscore (A : Finset (Fin m)) : maskScore U' X A = maskScore U ρ.matrix A := by
    dsimp only [maskScore]
    rw [cmask,←map_mul,tr]
  have eq (j : Fin m) : relativeSquare b.weights
      ((MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U').map X) =
      Affinity.collision (γ j) b := by
    rw [cmask]
    exact collision_in_eigenbasis (γ j) b
  have H := diagonal_core_gain U' mul X hX b.weights b.weights_nonneg b.weights_sum ref D K η hD hK hη hη'
  simp_rw [eq, mscore] at H
  simpa only [DensityMatrix.vonNeumann, Entropy.shannon, sub_neg_eq_add] using H





end Nonadditivity.SMFiniteTilt

end

/-! The finite collision gain on the actual mask channel, in bits.
Diagonalizing the reference state and restricting the twirl to the omitted
coordinates transports the diagonal estimate to an arbitrary mask. -/

open Nonadditivity
open Nonadditivity.SMFiniteTilt

open Affinity Collision Channels Entropy NonadditiveSingleWeight Finset
open scoped Matrix MatrixOrder ComplexOrder

theorem solution {p m r : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Mat d))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat d)*(U z : Mat d) = c • (U (y+z) : Mat d))
    (ρ : DensityMatrix d) (T : Fin m → Bool) (e : Fin r ≃ {i : Fin m // i ∉ trueSites T})
    (K η : ℝ) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1) : FixedMaskGain U ρ T e K η := by
  let S := trueSites T
  let D := (Fintype.card d : ℝ)
  classical
  let V (y : Fin r → ZMod p) := U (ExteriorTwirl.extend S e y)
  have mv (y z : Fin r → ZMod p) : ∃ c : ℂ, Complex.normSq c = 1 ∧
      (V y : Matrix d d ℂ) * (V z : Matrix d d ℂ) = c • (V (y+z) : Matrix d d ℂ) := by
    simpa only [V,ExteriorTwirl.extend_add] using hm (ExteriorTwirl.extend S e y) (ExteriorTwirl.extend S e z)
  have lifted (t : Fin r → Bool) : (MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ =
      (MaskAction.conditionalChannel t V).output ρ :=
    Entropy.DensityMatrix.ext (ExteriorTwirl.conditional_map S e U t ρ.matrix)
  let z : Fin r → Bool := fun _ => false
  have emptyMask : ExteriorTwirl.liftMask S e z = (fun i => decide (i ∈ S)) := by
    funext i
    by_cases h : i ∈ S <;> simp [ExteriorTwirl.liftMask,z,h]
  have v0 : MaskAction.conditionalChannel z V = KrausChannel.uniformUnitary V := by
    have he (y : Fin r → ZMod p) : MaskAction.erase z y = y := by ext i; simp [MaskAction.erase,z]
    simp [MaskAction.conditionalChannel,he]
  have base : (KrausChannel.uniformUnitary V).output ρ = coreState U ρ S := by
    simpa only [v0,emptyMask,coreState] using (lifted z).symm
  have insertMask (j : Fin r) :
      ExteriorTwirl.liftMask S e (fun k => decide (k ∈ ({j}:Finset (Fin r)))) =
        (fun i => decide (i ∈ insert (e j).val S)) := by
    funext i
    by_cases h : i ∈ S
    · simp [ExteriorTwirl.liftMask,h]
    · have eq : e.symm ⟨i,h⟩ = j ↔ i = (e j).val := by
        rw [Equiv.symm_apply_eq]; exact Subtype.ext_iff
      simp [ExteriorTwirl.liftMask,h,eq]
  have adj (j : Fin r) : (MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin r)))) V).output ρ =
      coreState U ρ (insert (e j).val S) := by
    simpa only [coreState,insertMask] using (lifted (fun k => decide (k ∈ ({j}:Finset (Fin r))))).symm
  have score (t : Fin r → Bool) : maskScore V ρ.matrix (trueSites t) =
      ((MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ).purity := by
    have hmask : (fun i => decide (i ∈ Finset.univ.filter (fun k => t k = true))) = t := by
      funext i
      cases h : t i <;> simp [h]
    dsimp only [maskScore, trueSites]
    rw [hmask,lifted]
    have h1 := congrArg Complex.re ((MaskAction.conditionalChannel t V).output ρ).trace_square_eq_purity
    exact h1
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have bound := twirl_gain V mv ρ D K η hD hK hη hη'
  dsimp only at bound
  simp_rw [base, adj, score] at bound
  exact bound
