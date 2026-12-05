-- Prove2me | Theorems.hex_b9.hex_9d.Thm_Nonadditivity_SMFiniteTilt_weighted_phase_bound
-- name    : Nonadditivity.SMFiniteTilt.weighted_phase_bound
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:02.717638+00:00
-- url     : https://prove2.me/theorems/b99d4311-5ab1-5809-8db3-2eaca6d5125b
-- title:
--   Weighted phase perturbations can only decrease the expected masked
-- statement:
--   Weighted phase perturbations can only decrease the expected masked
--   purity. The phase may be any contraction obtained as a function of the
--   full-twirl eigenvalues, including on their zero eigenspace.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltPhase.lean#L101-L173

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_17.hex_66.Def_CapacityGap_SMFiniteTiltPhase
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

/-! The weighted Hilbert--Schmidt boundary estimate for a physical Weyl twirl. -/

open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Collision Channels Finset
open scoped Matrix ComplexOrder





variable {d : Type*} [Fintype d] [DecidableEq d]

theorem Nonadditivity.SMFiniteTilt.weighted_phase_bound {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c=1 ∧
      (U y : Matrix d d ℂ)*(U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ)))
    (K η : ℝ) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1)
    (f : ℝ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    let phase := Matrix.diagonal (fun i => f (b i))
    (Fintype.card (Fin m → ZMod p):ℝ)⁻¹ * ∑ y, phaseWeight p η K y *
        (ρ * phase * ((U y : Matrix d d ℂ)*ρ*(U y : Matrix d d ℂ)ᴴ) * phaseᴴ).trace.re ≤
      ∑ t, Tilt.maskMass η t * (K⁻¹^(trueSites t).card * maskScore U ρ (trueSites t)) := by sorry
