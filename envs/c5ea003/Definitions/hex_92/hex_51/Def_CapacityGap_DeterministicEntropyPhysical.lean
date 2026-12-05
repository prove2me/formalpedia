-- Prove2me | Definitions.hex_92.hex_51.Def_CapacityGap_DeterministicEntropyPhysical
-- name    : CapacityGap_DeterministicEntropyPhysical
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:12:33.581834+00:00
-- url     : https://prove2.me/theorems/9251de0b-cbdc-562c-b63e-b44b138b4624
-- title:
--   The Fourier record on a list of physical forms, with its own completion
-- statement:
--   The Fourier record on a list of physical forms, with its own completion
--   and Schur commutation matrix in each local block.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicEntropyPhysical.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_8b.hex_9b.Def_CapacityGap_AxisSpectrum
import Definitions.hex_f5.hex_bf.Def_CapacityGap_DeterministicEntropyGeometry
import Definitions.hex_12.hex_51.Def_CapacityGap_PhysicalRecord
import Definitions.hex_b2.hex_96.Def_CapacityGap_RecoveryFrame
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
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
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Analysis.SpecialFunctions.Exp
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
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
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
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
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

namespace Nonadditivity.ChartQuery
end Nonadditivity.ChartQuery

namespace Nonadditivity.FineWindow
end Nonadditivity.FineWindow

namespace Nonadditivity.MeanAcceptance
end Nonadditivity.MeanAcceptance

namespace Nonadditivity.PhysicalQueries
end Nonadditivity.PhysicalQueries

/-! The Fourier record on a list of physical forms, with its own completion
and Schur commutation matrix in each local block. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Finset RandomForm PhysicalSprinkling BlockGeometry BlockCoordinates ColorGeometry LocalChart
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool

def localMask (b : Mask) (j : Fin n) := bits ((A j).C (sectionMask b j))
def coreMask (b : Mask) : Mask := join (localMask A b)
def color (b c : Mask) (j : Fin n) := RegularMasks.color (localMask A b j) (sectionMask c j)
abbrev idx (b c : Mask) (t : Fin 4) (j : Fin n) := coords (color A b c j) t





theorem local_core (b c : Mask) (j : Fin n) :
    CoreCompletion.radical (Geometry.oneForm (fun i => (A i).J) j) (SchurProjection.coreSpan (idx A b c 0 j)) = ⊥ := by
  change CoreCompletion.radical (Geometry.oneForm (fun i => (A i).J) j) (SchurProjection.coreSpan (K:=ZMod p) (coords (RegularMasks.color (localMask A b j) (sectionMask c j)) 0))=⊥
  rw [ColorGeometry.span,ColorGeometry.core_positions,show sites (localMask A b j)=_ from sites_bits _]
  exact (A j).core_regular _



theorem invertible (b c : Mask) (j : Fin n) :
    IsUnit ((ChartCore.matrix (A j).J).submatrix (idx A b c 0 j) (idx A b c 0 j)).det :=
  SchurProjection.minor_isUnit (A j).J _ (A j).two_ne_zero (local_core A b c j)

theorem disjoint (b c : Mask) (j : Fin n) (k t) : idx A b c 0 j k≠idx A b c 1 j t :=
  away _ (by decide : (0:Fin 4)≠1) _ _



abbrev words (b c : Mask) := Geometry.words (fun i => (A i).J) (idx A b c 0) (idx A b c 1) (disjoint A b c) (invertible A b c)
abbrev query (b c : Mask) (j : Fin n) (i) := Geometry.query (fun i => (A i).J) (idx A b c 0) (invertible A b c) j (idx A b c 2 j i)





section Word
open SchurRectangle
variable (b c : Fin (n*m) → Bool)

abbrev V (j : Fin n) := Fin (positions (color A b c j) 1).card → ZMod p
abbrev q (j : Fin n) := (positions (color A b c j) 2).card
abbrev W := Geometry.support (fun i => (A i).J) (idx A b c 0) (idx A b c 1)

def coordinate (j : Fin n) (w : W A b c) : V A b c j := (words A b c).symm w j



def parity (j : Fin n) (i : Fin (q A b c j)) : V A b c j →ₗ[ZMod p] ZMod p :=
  (LinearMap.proj i).comp ((schur (idx A b c 2 j) (idx A b c 1 j) (idx A b c 0 j) (A j).J).toLin')



end Word
open QIT Entropy Channels SprinkledMask FourierRecord
open scoped MatrixOrder ComplexOrder
structure Record (b c : Mask) where
  ret : Submodule (ZMod p) (Geometry.coreSpace (p := p) (idx A b c 0))
  coeff : W A b c → CMatrix ret
  unitMass : ∑ w, mass (Flagged.bellAmplitude (coeff w)) = 1
  effect : ∀ j, Fin (q A b c j) → ZMod p → CMatrix (ret × ret)

namespace Record
variable {A : Fin n → RecoveryFrame p m} {b c : Fin (n*m) → Bool} (R : Record A b c)

def prob (w : W A b c) := mass (Flagged.bellAmplitude (R.coeff w))
theorem prob_nonneg (w : W A b c) : 0 ≤ R.prob w := mass_nonneg _
def density (w : W A b c) := ket (Flagged.bellAmplitude (R.coeff w))
def information := (DensityMatrix.mixture R.prob R.prob_nonneg R.unitMass R.density).vonNeumann -
    ∑ w, R.prob w * (R.density w).vonNeumann

def error (j : Fin n) (i : Fin (q A b c j)) := ∑ w, R.prob w *
  (1 - ((R.density w).matrix * R.effect j i (parity A b c j i (coordinate A b c j w))).trace.re)

end Record

abbrev rowIndex (b c : Mask) (j : Fin n) (i : Fin (q A b c j)) :=
  finProdFinEquiv (j,idx A b c 2 j i)





variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
abbrev F := Geometry.manyForm (fun i => (A i).J)
theorem alternating : (F A).IsAlt :=
  Geometry.alt _ (fun i => ChartCore.matrix_isAlt (A i).J (A i).two_ne_zero)
theorem nonsingular : (F A).Nondegenerate :=
  Geometry.nondegenerate _ (fun i => ChartCore.matrix_isAlt (A i).J (A i).two_ne_zero)
    (fun i => (A i).regular_form)

variable (Y : CoreTensor.Representation (F A) d)
abbrev noise := DualMask.displacement (F A) (alternating A) (nonsingular A) Y
abbrev output (ρ : DensityMatrix d) (b : Mask) :=
  PhysicalRecord.masked (F A) (alternating A) (nonsingular A) Y b ρ
def residualRejection (z : DensityMatrix d) (P : CMatrix d) (k : ℝ) : ℝ :=
  1-(P*CFC.sqrt z.matrix*P*CFC.sqrt z.matrix).trace.re/k



end Nonadditivity.DeterministicEntropy.Physical


