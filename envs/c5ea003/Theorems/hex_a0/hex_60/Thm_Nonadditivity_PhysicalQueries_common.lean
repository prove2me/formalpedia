-- Prove2me | Theorems.hex_a0.hex_60.Thm_Nonadditivity_PhysicalQueries_common
-- name    : Nonadditivity.PhysicalQueries.common
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:51:22.913043+00:00
-- url     : https://prove2.me/theorems/a0609b71-3495-58ea-9ca2-48fe87d84a39
-- title:
--   The chart is fixed at the completed core, before the density, enlargement
-- statement:
--   The chart is fixed at the completed core, before the density, enlargement
--   and query family. A single coefficient family both witnesses the entropy
--   bounds and supplies the word states measured at every query.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/PhysicalQueries.lean#L35-L114

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_8b.hex_9b.Def_CapacityGap_AxisSpectrum
import Definitions.hex_56.hex_82.Def_CapacityGap_BlockGeometry
import Definitions.hex_47.hex_25.Def_CapacityGap_MaskWindow
import Definitions.hex_12.hex_51.Def_CapacityGap_PhysicalRecord
import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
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
import Mathlib.LinearAlgebra.BilinearForm.Properties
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
import Mathlib.Logic.Equiv.Fintype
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

namespace Nonadditivity.AxisBlocks
end Nonadditivity.AxisBlocks

namespace Nonadditivity.AxisReadout
end Nonadditivity.AxisReadout

namespace Nonadditivity.BlockCompletion
end Nonadditivity.BlockCompletion

namespace Nonadditivity.ChartQuery
end Nonadditivity.ChartQuery

namespace Nonadditivity.FineWindow
end Nonadditivity.FineWindow

namespace Nonadditivity.MeanAcceptance
end Nonadditivity.MeanAcceptance

/-! A common Fourier-record ensemble and all of its coordinate tests on the
original physical mask states of one channel, in one completed core chart. -/

open Nonadditivity
open QIT Entropy Channels CoreTensor FourierRecord PhysicalRecord
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder
universe w
variable {p m : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool





variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (h₂ : (2:ZMod p)≠0) (X : Representation B d) (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d)
include h₂ hd

theorem Nonadditivity.PhysicalQueries.common (core : Mask) (S : Submodule (ZMod p) (Fin m → ZMod p)) (hS : DualMask.retained core=S)
    (hcore : CoreCompletion.radical B S=⊥) :
    ∃ (r : Submodule (ZMod p) S) (s : Submodule (ZMod p) (B.orthogonal S)),
      Fintype.card S=Fintype.card r*Fintype.card r ∧
      Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s ∧
      ∀ (a : DensityMatrix d) (mask : Mask) (U : Submodule (ZMod p) (B.orthogonal S)),
      DualMask.retained mask=CoreMaskTwirl.total B S U →
      ∃ (C : U → CMatrix r) (hC : ∑ w,mass (Flagged.bellAmplitude (C w))=1),
        (masked B ha hn X core a).vonNeumann-(masked B ha hn X mask a).vonNeumann ≤
          shannon (fun w => mass (Flagged.bellAmplitude (C w))) ∧
        (DensityMatrix.mixture (fun w => mass (Flagged.bellAmplitude (C w)))
          (fun _ => mass_nonneg _) hC (fun w => ket (Flagged.bellAmplitude (C w)))).vonNeumann -
          (∑ w,mass (Flagged.bellAmplitude (C w))*(ket (Flagged.bellAmplitude (C w))).vonNeumann) ≤
          (PhysicalSprinkling.sites core).card*Real.log (p:ℝ) -
            2*(Real.log (Fintype.card d)-(masked B ha hn X core a).vonNeumann) ∧
        ∀ (Q : Type w) (loc : Q → Fin m) (v : Q → B.orthogonal S), (∀ i,v i∉U) →
        ∀ (P : Q → CMatrix d) (k : ℝ), 0<k →
        (∀ i,0≤P i ∧ P i≤1) →
        (∀ i, (MaskAction.conditionalChannel core (DualMask.displacement B ha hn X)).map (P i) ≤ k • 1) →
        (∀ i, (MaskAction.conditionalChannel (Function.update core (loc i) true)
          (DualMask.displacement B ha hn X)).map (P i)=P i) →
        (∀ i,DualMask.retained (Function.update core (loc i) true)=
          CoreMaskTwirl.total B S (Submodule.span (ZMod p) {v i})) →
        (∀ i,DualMask.retained (Function.update mask (loc i) true)=
          CoreMaskTwirl.total B S (U ⊔ Submodule.span (ZMod p) {v i})) →
        ∃ A : Q → ZMod p → CMatrix (r×r),
          (∀ i y,0≤A i y ∧ A i y≤1) ∧ (∀ i,(∑ y,A i y)≤((p:ℝ)*k) • 1) ∧
          ∀ i,
          let α := masked B ha hn X (Function.update mask (loc i) true) a
          let old := masked B ha hn X (Function.update core (loc i) true) a
          let b := masked B ha hn X mask a
          (α.matrix*P i).trace=(old.matrix*P i).trace ∧
          k*(∑ w,mass (Flagged.bellAmplitude (C w))*((ket (Flagged.bellAmplitude (C w))).matrix*
            A i ((B.restrict (B.orthogonal S)) (v i) w.val)).trace.re) =
            (P i*CFC.sqrt b.matrix*P i*CFC.sqrt b.matrix).trace.re := by sorry
