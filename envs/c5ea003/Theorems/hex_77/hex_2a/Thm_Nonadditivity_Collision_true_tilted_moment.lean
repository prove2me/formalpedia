-- Prove2me | Theorems.hex_77.hex_2a.Thm_Nonadditivity_Collision_true_tilted_moment
-- name    : Nonadditivity.Collision.true_tilted_moment
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:14:47.181848+00:00
-- url     : https://prove2.me/theorems/772ab85a-abad-5591-af65-38fb3b503c8d
-- title:
--   The integrated tilted moment on arbitrary completed cores is bounded by
-- statement:
--   The integrated tilted moment on arbitrary completed cores is bounded by
--   the true Bernoulli tilted purity at the sprinkled parameter.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CollisionAffinity.lean#L449-L508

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

/-! The physical sandwiched collision trace in the conditional entropy bound. -/

open Nonadditivity
open Nonadditivity.Collision
open Channels Filter
open scoped Matrix MatrixOrder ComplexOrder Topology

theorem Nonadditivity.Collision.true_tilted_moment {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Entropy.DensityMatrix d) (C : (Fin m → Bool) → Finset (Fin m))
    (r : (Fin m → Bool) → ℕ) (e : ∀ b, Fin (r b) ≃ {i : Fin m // i ∉ C b})
    (hC : ∀ b, trueSites b ⊆ C b) {D K l s : ℝ} (hD : 0 ≤ D) (hK : 1 ≤ K)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑ b : Fin m → Bool, Tilt.maskMass l b *
      (Real.exp (completionShift p K (trueSites b) (C b))*exteriorMoment U ρ (C b) (e b) D K s)) ≤
      (∑ x : Fin m → Bool, Tilt.maskMass (l+(1-l)*s) x *
        (K⁻¹ ^ (trueSites x).card*(D*((MaskAction.conditionalChannel x U).output ρ).purity))) := by sorry
