-- Prove2me | Definitions.hex_fb.hex_da.Def_CapacityGap_CollisionAffinity
-- name    : CapacityGap_CollisionAffinity
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:10:32.727746+00:00
-- url     : https://prove2.me/theorems/fbdace1c-ca0b-548a-a4c4-b9bdbdddd19e
-- title:
--   The physical sandwiched collision trace in the conditional entropy bound
-- statement:
--   The physical sandwiched collision trace in the conditional entropy bound.
--
--   The actual Kraus output associated with an arbitrary retained coordinate set. The physical tilted purity after independently sprinkling only outside S. The retained sites of a Boolean mask.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CollisionAffinity.lean

import Definitions.hex_4d.hex_12.Def_CapacityGap_Contact
import Definitions.hex_4e.hex_f5.Def_CapacityGap_MaskDerivative
import Definitions.hex_bf.hex_dc.Def_CapacityGap_EntropyTwirl
import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Definitions.hex_4a.hex_56.Def_CapacityGap_Collision
import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_41.hex_b4.Def_CapacityGap_ExteriorTwirl
import Definitions.hex_aa.hex_6f.Def_CapacityGap_MaskAffinity
import Definitions.hex_d1.hex_46.Def_Nonadditivity_EntropyMixtures
import Definitions.hex_be.hex_2c.Def_Nonadditivity_QuantumHolevo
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

namespace Nonadditivity.MaskChains
end Nonadditivity.MaskChains

namespace Nonadditivity.MaskIntersection
end Nonadditivity.MaskIntersection

namespace Nonadditivity.MaskLipschitz
end Nonadditivity.MaskLipschitz

namespace Nonadditivity.MaskedPurity
end Nonadditivity.MaskedPurity

/-! The physical sandwiched collision trace in the conditional entropy bound. -/
noncomputable section
namespace Nonadditivity.Collision
open Channels Filter
open scoped Matrix MatrixOrder ComplexOrder Topology










/-- The actual Kraus output associated with an arbitrary retained coordinate set. -/
def coreState {d : Type*} [Fintype d] [DecidableEq d] {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (ρ : Entropy.DensityMatrix d)
    (S : Finset (Fin m)) : Entropy.DensityMatrix d :=
  (MaskAction.conditionalChannel (fun i => decide (i ∈ S)) U).output ρ

/-- The physical tilted purity after independently sprinkling only outside S. -/
def exteriorMoment {d : Type*} [Fintype d] [DecidableEq d] {m r p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (ρ : Entropy.DensityMatrix d)
    (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) (D K s : ℝ) : ℝ :=
  ∑ t : Fin r → Bool, Tilt.maskMass s t * (K⁻¹ ^ (Finset.univ.filter (fun i => t i = true)).card *
    (D*((MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ).purity))











/-- The retained sites of a Boolean mask. -/
def trueSites {m : ℕ} (b : Fin m → Bool) := Finset.univ.filter (fun i => b i = true)

/-- Penalty for replacing a mask by a completed supermask. -/
def completionShift {m : ℕ} (p : ℕ) (K : ℝ) (T C : Finset (Fin m)) : ℝ :=
  -(T.card:ℝ)*Real.log K - ((C.card-T.card:ℕ):ℝ)*Real.log ((p:ℝ)*K)


































end Nonadditivity.Collision


