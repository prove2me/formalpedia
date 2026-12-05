-- Prove2me | Theorems.hex_ef.hex_a1.Thm_Nonadditivity_SMFiniteTilt_wide_original_effects
-- name    : Nonadditivity.SMFiniteTilt.wide_original_effects
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:52:18.908799+00:00
-- url     : https://prove2.me/theorems/efa18bec-a261-5289-b73d-9b301c4bdb4f
-- title:
--   Lemma S17 at its specified finite parameters
-- statement:
--   Lemma S17 at its specified finite parameters. The rejection bound is
--   uniform in the joint input and in the number of constituent blocks.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltWideAccuracy.lean#L11-L135

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_32.hex_48.Def_CapacityGap_CatalogueSharpParameters
import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
import Definitions.hex_8e.hex_cc.Def_CapacityGap_SMFiniteBin
import Definitions.hex_7c.hex_21.Def_CapacityGap_SMFiniteTiltBoundary
import Definitions.hex_b4.hex_7f.Def_CapacityGap_SMFiniteTiltFixed
import Definitions.hex_1b.hex_07.Def_CapacityGap_SMFiniteTiltPolynomial
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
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
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

namespace Nonadditivity.SMFiniteContact
end Nonadditivity.SMFiniteContact

namespace Nonadditivity.SMPhysicalSecants
end Nonadditivity.SMPhysicalSecants

/-! The finite original mask tests at the revised prime cutoff. -/

open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Affinity Collision Entropy Finset MaskDerivative PhysicalSprinkling SMFiniteBin
open scoped Matrix ComplexOrder MatrixOrder

theorem Nonadditivity.SMFiniteTilt.wide_original_effects {p m : ℕ} [Fact p.Prime] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p m d) (ρ : DensityMatrix d) (Q : QualitativeParameters.Bounds p)
    (hm : 0 < m) {ε : ℝ} (big : 336 ≤ Real.log (p:ℝ))
    (radial : ∑ v, Q.u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*P.W v).trace ≤
      (2:ℝ)^((m:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε))) :
    let K := (p:ℝ)/Q.root
    let h := fun v => mean (deficit P ρ) v / ((m:ℝ)*Real.log 2)
    let δ := Q.l*Real.logb 2 K - Real.logb 2 (1+Q.k*Q.u^2)/2+ε - h Q.l
    let ω := 4/(10^6*Real.log (p:ℝ))
    δ ≤ DeterministicCatalogue.sharpShortfall p →
    ∃ L : ((Fin m → Bool) × Fin m) → Mat d,
      (∀ j, 0 ≤ L j ∧ L j ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
        (MaskAction.conditionalChannel j.1 P.U).map (L j) ≤ K⁻¹ • (1 : Mat d) ∧
        (MaskAction.conditionalChannel (Function.update j.1 j.2 true) P.U).map (L j) = L j) ∧
      (∑ j, omittedWeight Q.l j*(1-((state P ρ (Function.update j.1 j.2 true)).matrix*L j).trace.re)) ≤ 3*ω := by sorry
