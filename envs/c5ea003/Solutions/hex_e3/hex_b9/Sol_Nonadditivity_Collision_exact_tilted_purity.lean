-- Prove2me | solution 1 for Nonadditivity.Collision.exact_tilted_purity
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:21:01.93536+00:00
-- url     : https://prove2.me/submissions/81329647-4dce-43af-b49a-4630e94b16bf

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_fb.hex_da.Def_CapacityGap_CollisionAffinity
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
import Theorems.hex_88.hex_83.Thm_Nonadditivity_MaskedPurity_parseval

/-! Change of mask law and evaluation of the mean masked Weyl purity.
All statements are finite sums and apply at any total coordinate count. -/
namespace Nonadditivity.Tilt

open Finset





/-- The change from masks to weight moments used in the all-length converse. -/
theorem averagedMaskedScore {m : ℕ} {V : Type*} [Fintype V]
    (w : ℝ) (support : V → Finset (Fin m)) (a : V → ℝ) :
    (∑ b : Fin m → Bool, (∏ i, if b i then w else 1-w) *
      (∑ v, (if ∀ i ∈ support v, b i = true then (1:ℝ) else 0) * a v)) =
    ∑ v, w ^ (support v).card * a v := by
  classical
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_mul, supportSurvival]














end Nonadditivity.Tilt

/-! The physical sandwiched collision trace in the conditional entropy bound. -/

open Nonadditivity
open Nonadditivity.Collision
open Channels Filter
open scoped Matrix MatrixOrder ComplexOrder Topology

theorem solution {m : ℕ} {d L : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [Fintype L] [Nonempty L] [DecidableEq L] (W : L → Matrix d d ℂ)
    (hcard : Fintype.card L = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (ρ : Entropy.DensityMatrix d) (σ : (Fin m → Bool) → Entropy.DensityMatrix d)
    (supp : L → Finset (Fin m))
    (hmask : ∀ t j, ((σ t).matrix * W j).trace =
      if ∀ i ∈ supp j, t i = true then (ρ.matrix * W j).trace else 0)
    {v K : ℝ} (hv : 0 ≤ v) (hv' : v < 1) (hK : 0 < K) :
    let x := 1-v+v/K
    let w := (v/K)/x
    (∑ t, Tilt.maskMass v t * (K⁻¹^(trueSites t).card*((Fintype.card d:ℝ)*(σ t).purity))) =
      x^m * ∑ j, w^(supp j).card*Complex.normSq (ρ.matrix*W j).trace := by
  classical
  let x := 1-v+v/K
  let w := (v/K)/x
  let a (j : L) := Complex.normSq (ρ.matrix*W j).trace
  have hx : 0 < x := add_pos_of_pos_of_nonneg (sub_pos.mpr hv') (div_nonneg hv hK.le)
  have h1 : x*w = v/K := by dsimp [w]; field_simp
  have h0 : x*(1-w) = 1-v := by dsimp [x] at *; rw [mul_sub,mul_one,h1]; ring
  have prob (t : Fin m → Bool) : Tilt.maskMass v t * K⁻¹^(trueSites t).card = x^m*Tilt.maskMass w t := by
    have pw : (∏ i, if t i then K⁻¹ else 1) = K⁻¹^(trueSites t).card := by
      simp [trueSites,Finset.prod_ite]
    rw [←pw]
    unfold Tilt.maskMass
    rw [← Finset.prod_mul_distrib]
    have constant : (∏ _i : Fin m, x) = x^m := by simp
    rw [←constant, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases t i <;> simp [h0,h1,div_eq_mul_inv]
  have purity (t : Fin m → Bool) : (Fintype.card d:ℝ)*(σ t).purity =
      ∑ j, (if ∀ i ∈ supp j, t i = true then (1:ℝ) else 0) * a j := by
    rw [MaskedPurity.parseval W hcard horth]
    apply Finset.sum_congr rfl
    intro j _
    rw [hmask]
    split <;> simp [a]
  change _ = x^m*_
  simp_rw [←mul_assoc (Tilt.maskMass v _) (K⁻¹^_),prob,purity,mul_assoc (x^m)]
  rw [←Finset.mul_sum]
  exact congrArg (x^m * ·) (Tilt.averagedMaskedScore w supp a)
