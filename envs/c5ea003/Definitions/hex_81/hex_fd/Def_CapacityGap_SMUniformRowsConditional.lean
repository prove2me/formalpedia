-- Prove2me | Definitions.hex_81.hex_fd.Def_CapacityGap_SMUniformRowsConditional
-- name    : CapacityGap_SMUniformRowsConditional
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:09:43.465769+00:00
-- url     : https://prove2.me/theorems/81fdb547-1ab3-5b05-9fb6-de955379801a
-- title:
--   Strong subadditivity for the classical answers of independent rows and
-- statement:
--   Strong subadditivity for the classical answers of independent rows and
--   their common quantum memory. Entropies below are in nats.
--
--   The classical basis label is adjoined to each word's original matrix. Fiber size times H(Y|Z) in nats, where the cq state is formed on the original word-conditioned quantum register. Empty fibers contribute zero.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMUniformRowsConditional.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_cb.hex_e1.Def_CapacityGap_SMUniformRowsQuantum
import Definitions.hex_ee.hex_44.Def_QIT_Information_Entropy_ConditionalEntropyConcavity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Jensen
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
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic

/-! Strong subadditivity for the classical answers of independent rows and
their common quantum memory. Entropies below are in nats. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Entropy Channels PosteriorEntropy Finset
open FlagEntropy (toState toState_entropy)
open scoped Classical Matrix NNReal

variable {X Y d : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype d] [DecidableEq d] [Nonempty d]

 abbrev average {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (ρ : X → DensityMatrix D) (s : Finset X) : DensityMatrix D :=
  posterior (fun _ => 1) (fun _ => zero_le_one) ρ s

 theorem count_mass (s : Finset X) : TreeBudget.mass (fun _ => (1 : ℝ)) s = s.card := by
  simp [TreeBudget.mass]

 theorem positive_mass (s : Finset X) (hs : s.Nonempty) :
    0 < TreeBudget.mass (fun _ => (1:ℝ)) s := by rw [Nonadditivity.SMUniformRows.count_mass]; exact_mod_cast hs.card_pos



/-- The classical basis label is adjoined to each word's original matrix. -/
 def tagged (f : X → Y) (ρ : X → DensityMatrix d) (x : X) : DensityMatrix (Y × d) :=
  let τ := (QIT.Classical.basisState (f x)).prod (toState (ρ x))
  ⟨τ.matrix,τ.pos,τ.trace_eq_one⟩





 def ensemble {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (ρ : X → DensityMatrix D) (s : Finset X) (hs : s.Nonempty) (f : X → Y) : QIT.Ensemble Y D where
  probs y := ⟨_, prob_pos _ (fun _ => zero_le_one) s f y⟩
  weights_sum := by
    apply NNReal.eq
    rw [NNReal.coe_sum]
    exact prob_sum _ _ _ (Nonadditivity.SMUniformRows.positive_mass s hs)
  states y := toState (Nonadditivity.SMUniformRows.average ρ (cell s f y))





/-- Fiber size times H(Y|Z) in nats, where the cq state is formed on the
original word-conditioned quantum register. Empty fibers contribute zero. -/
def rowConditional (f : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) : ℝ :=
  s.card * ((toState (Nonadditivity.SMUniformRows.average (Nonadditivity.SMUniformRows.tagged f ρ) s)).conditionalEntropy * Real.log 2)







end Nonadditivity.SMUniformRows


