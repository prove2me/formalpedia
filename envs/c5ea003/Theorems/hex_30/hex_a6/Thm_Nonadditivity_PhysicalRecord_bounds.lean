-- Prove2me | Theorems.hex_30.hex_a6.Thm_Nonadditivity_PhysicalRecord_bounds
-- name    : Nonadditivity.PhysicalRecord.bounds
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:50:46.749956+00:00
-- url     : https://prove2.me/theorems/30a62b19-14a2-5046-a026-5e491f5e6608
-- title:
--   Fixing a completed core fixes its chart for all enlargements, all physical
-- statement:
--   Fixing a completed core fixes its chart for all enlargements, all physical
--   inputs and all measures on those inputs. Both inequalities below concern one word ensemble.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/PhysicalRecord.lean#L39-L80

import Definitions.hex_12.hex_51.Def_CapacityGap_PhysicalRecord
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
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

/-! For the original physical mask channels, the same ensemble obeys both entropy bounds. -/

open Nonadditivity
open Nonadditivity.PhysicalRecord
open Finset Channels Entropy CoreTensor FourierRecord
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]





variable {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (h₂ : (2:ZMod p)≠0) (X : Representation B d) (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d)
include h₂ hd

theorem Nonadditivity.PhysicalRecord.bounds (core : Fin m → Bool) (S : Submodule (ZMod p) (Fin m → ZMod p)) (hS : DualMask.retained core=S)
    (hcore : CoreCompletion.radical B S=⊥) :
    ∃ (r : Submodule (ZMod p) S) (s : Submodule (ZMod p) (B.orthogonal S))
      (C : Representation (B.restrict (B.orthogonal S)) s)
      (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix (r×s) (r×s) ℂ),
      Fintype.card S=Fintype.card r*Fintype.card r ∧
      Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s ∧
      (∀ (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S)),
        DualMask.retained mask=CoreMaskTwirl.total B S U → ∀ b : Matrix d d ℂ,
          g ((MaskAction.conditionalChannel mask (DualMask.displacement B ha hn X)).map b) =
            ResidualTwirl.twirl (B.restrict (B.orthogonal S)) C U (g b)) ∧
      ∀ (a : DensityMatrix d) (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S)),
        DualMask.retained mask = CoreMaskTwirl.total B S U →
        ∃ D : U → Matrix r r ℂ,
          (∑ u, D u ⊗ₖ C.W u.val) = ((Real.sqrt (Fintype.card s):ℝ):ℂ) •
            Affinity.root (ChartTransport.state g (masked B ha hn X mask a)) ∧
          ∃ hD : ∑ u, mass (Flagged.bellAmplitude (D u))=1,
            (masked B ha hn X core a).vonNeumann-(masked B ha hn X mask a).vonNeumann ≤
              shannon (fun u => mass (Flagged.bellAmplitude (D u))) ∧
            (vectorEnsemble (fun u => Flagged.bellAmplitude (D u)) hD).holevoInformation*Real.log 2 ≤
              2*((masked B ha hn X core a).vonNeumann-Real.log (Fintype.card s)) := by sorry
