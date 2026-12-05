-- Prove2me | solution 1 for Nonadditivity.Collision.exteriorMoment_pos
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:11:45.071794+00:00
-- url     : https://prove2.me/submissions/4bdbd828-9f84-4e0d-8423-596120568360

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

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/









/-!
# Entropy and purity components of `nonadditivity.tex`

The results in the first sections are unconditional statements about finite
probability distributions and complex positive semidefinite matrices. Entropies
use natural logarithms. Divide by `Real.log 2` to obtain the paper's convention.

The Bell weight computation proves the Shannon entropy of the actual list of
weights. It does not claim to prove the quantum mixture entropy inequality,
the complementary-output entropy identity, or the Weyl extension theorem.
-/

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section















/-! ## Actual finite quantum density matrices -/





















































/-! ## Bell-mixture weights (the classical component of Lemma `bell`) -/









/-! ## The actual Bell-vector unitary identity -/







end

end Nonadditivity.Entropy

/-! The physical sandwiched collision trace in the conditional entropy bound. -/

open Nonadditivity
open Nonadditivity.Collision
open Channels Filter
open scoped Matrix MatrixOrder ComplexOrder Topology

theorem solution {d : Type*} [Fintype d] [DecidableEq d] {m r p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (ρ : Entropy.DensityMatrix d)
    (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) {D K s : ℝ}
    (hD : 0 < D) (hK : 0 < K) (hs : 0 ≤ s) (hs' : s < 1) :
    0 < exteriorMoment U ρ S e D K s := by
  let t0 : Fin r → Bool := fun _ => false
  let term (t : Fin r → Bool) := Tilt.maskMass s t * (K⁻¹ ^ (Finset.univ.filter (fun i => t i = true)).card *
    (D*((MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ).purity))
  have hfactor (t : Fin r → Bool) : 0 < K⁻¹ ^ (Finset.univ.filter (fun i => t i = true)).card *
    (D*((MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ).purity) :=
    mul_pos (pow_pos (inv_pos.mpr hK) _) (mul_pos hD ((MaskAction.conditionalChannel _ U).output ρ).purity_pos)
  have hu (t : Fin r → Bool) : 0 ≤ Tilt.maskMass s t :=
    Finset.prod_nonneg (fun i _ => by cases t i <;> simp [hs,hs'.le])
  have h0 : 0 < Tilt.maskMass s t0 := by simpa [Tilt.maskMass,t0] using pow_pos (sub_pos.mpr hs') r
  exact (mul_pos h0 (hfactor t0)).trans_le (Finset.single_le_sum (s := Finset.univ) (f := term)
    (fun t _ => mul_nonneg (hu t) (hfactor t).le) (Finset.mem_univ t0))
