-- Prove2me | Definitions.hex_8f.hex_34.Def_CapacityGap_DeterministicChannels
-- name    : CapacityGap_DeterministicChannels
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:14:22.851347+00:00
-- url     : https://prove2.me/theorems/8f34abb4-3cfb-51c3-8929-65ae9d9c69de
-- title:
--   Ordered products of mask and dilation channels for even catalogue blocks
-- statement:
--   Ordered products of mask and dilation channels for even catalogue blocks.
--   The same chosen Weyl realization is used for both members of each pair.
--
--   An even block, including its deterministic commutation matrix. The chosen Weyl table and its dual-labeled physical displacements. These two physical channels share the realization of exactly the listed block.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DeterministicChannels.lean

import Definitions.hex_28.hex_b5.Def_CapacityGap_QualitativeParameters
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_6a.hex_39.Def_CapacityGap_DilationCapacity
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_6b.hex_8f.Def_CapacityGap_CatalogueEnumeration
import Definitions.hex_1a.hex_1b.Def_CapacityGap_DeterministicExceptional
import Definitions.hex_fb.hex_5a.Def_CapacityGap_NonadditiveRealization
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Sqrt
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
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic

/-! Ordered products of mask and dilation channels for even catalogue blocks.
The same chosen Weyl realization is used for both members of each pair. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational

/-- An even block, including its deterministic commutation matrix. -/
structure WeylBlock (p : ℕ) [Fact p.Prime] where
  half : ℕ
  form : Form (ZMod p) (2 * half)

variable {p : ℕ} [Fact p.Prime]

namespace WeylBlock

abbrev size (a : WeylBlock p) := 2 * a.half
abbrev bilinear (a : WeylBlock p) := (ChartCore.matrix (upper p a.form)).toBilin'

theorem nondegenerate (a : WeylBlock p) : a.bilinear.Nondegenerate := by
  apply Matrix.nondegenerate_toBilin'_iff.mpr
  exact Matrix.nondegenerate_of_det_ne_zero (by simpa using a.form.property.2)

def weyl (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :=
  Classical.choice (Dilation.finite_representation (upper p a.form) two a.nondegenerate.ker_eq_bot)

abbrev unitaryFamily (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :=
  DualMask.displacement a.bilinear (ChartCore.matrix_isAlt _ two) a.nondegenerate (a.weyl two)

/-- The chosen Weyl table and its dual-labeled physical displacements. -/
def system (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :
    PhysicalSprinkling.System p a.size (Fin (p ^ (a.size / 2))) :=
  SprinklingChart.system a.bilinear (ChartCore.matrix_isAlt _ two) a.nondegenerate two
    (a.weyl two) (Dilation.word_card p a.size ⟨a.half, by simp [size, two_mul]⟩)

/-- These two physical channels share the realization of exactly the listed block. -/
def mask (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :=
  FiniteQuantumChannel.ofKraus (Flagged.maskChannel l lo hi (a.unitaryFamily two))

def dilation (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :=
  FiniteQuantumChannel.ofKraus (Dilation.partner
    (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) (a.unitaryFamily two))





end WeylBlock

/-- Tensor product in list order; the empty product is the one-dimensional channel. -/
def channelProduct : List FiniteQuantumChannel → FiniteQuantumChannel
  | [] => FiniteQuantumChannel.ofKraus (KrausChannel.identity (ι := Unit))
  | P :: tail => tensorChannel P (channelProduct tail)



/-- Mask and dilation channels for an ordered list of possibly different
catalogue forms. Repeated forms and the symplectic padding are ordinary factors. -/
def maskProduct (xs : List (WeylBlock p)) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :=
  channelProduct (xs.map (fun a => a.mask two l lo hi))

def dilationProduct (xs : List (WeylBlock p)) (two : (2 : ZMod p) ≠ 0) :=
  channelProduct (xs.map (fun a => a.dilation two))





end Nonadditivity.DeterministicCatalogue


