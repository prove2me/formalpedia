-- Prove2me | Definitions.hex_3f.hex_1c.Def_CapacityGap_FourierRecord
-- name    : CapacityGap_FourierRecord
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:09:45.861354+00:00
-- url     : https://prove2.me/theorems/3f1c35fb-ac91-5b94-afbc-c99fc0a47310
-- title:
--   Operator normalization and bipartite marginals for the vectorized
-- statement:
--   Operator normalization and bipartite marginals for the vectorized
--   coefficients of the square root of a physical state.
--
--   Use a fixed coordinate pure state at zero mass, which makes the normalized ket total without perturbing any weighted state. The physical word ensemble with Born weights and normalized actual kets. The actual memory marginal after tracing out residual coordinates.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/FourierRecord.lean

import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
import Definitions.hex_82.hex_43.Def_CapacityGap_MaskAction
import Definitions.hex_3f.hex_7c.Def_CapacityGap_QITState
import Definitions.hex_93.hex_07.Def_CapacityGap_ShiftTests
import Definitions.hex_e8.hex_2d.Def_Nonadditivity_EntropyProducts
import Definitions.hex_96.hex_68.Def_Nonadditivity_PureChannelEntropy
import Definitions.hex_be.hex_2c.Def_Nonadditivity_QuantumHolevo
import Definitions.hex_ee.hex_44.Def_QIT_Information_Entropy_ConditionalEntropyConcavity
import Mathlib.Algebra.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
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
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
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

namespace Nonadditivity.RecordEntropy
end Nonadditivity.RecordEntropy

/-! Operator normalization and bipartite marginals for the vectorized
coefficients of the square root of a physical state. -/
noncomputable section
namespace Nonadditivity.FourierRecord
open Entropy Channels QIT
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate NNReal
variable {D W M : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Nonempty M]

def mass {I : Type*} [Fintype I] (v : I → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem mass_nonneg {I : Type*} [Fintype I] (v : I → ℂ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _



/-- Use a fixed coordinate pure state at zero mass, which makes the
normalized ket total without perturbing any weighted state. -/
def unitVec (v : D → ℂ) : D → ℂ :=
  if mass v = 0 then Pi.single (Classical.choice ‹Nonempty D›) 1
  else fun i => (((Real.sqrt (mass v))⁻¹ : ℝ):ℂ) * v i

theorem unit_norm (v : D → ℂ) : mass (unitVec v) = 1 := by
  by_cases h : mass v = 0
  · rw [unitVec, if_pos h]
    simp [mass, Pi.single_apply, apply_ite]
  · have hp := lt_of_le_of_ne (mass_nonneg v) (Ne.symm h)
    have hr : (Real.sqrt (mass v))⁻¹ * (Real.sqrt (mass v))⁻¹ * mass v = 1 := by
      field_simp [(Real.sqrt_pos.2 hp).ne']
      nlinarith only [Real.sq_sqrt hp.le]
    rw [unitVec, if_neg h]
    simpa only [mass, Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum] using hr

def ket (v : D → ℂ) : DensityMatrix D := pureState (unitVec v) (unit_norm v)





/-- The physical word ensemble with Born weights and normalized actual kets. -/
def vectorEnsemble (v : W → D → ℂ) (hv : ∑ w, mass (v w)=1) : QIT.Ensemble W D where
  probs w := ⟨mass (v w), mass_nonneg _⟩
  weights_sum := by
    apply NNReal.eq
    rw [NNReal.coe_sum]
    exact hv
  states w := FlagEntropy.toState (ket (v w))










omit [DecidableEq M] [Nonempty M] in
theorem mass_trace (C : Matrix M M ℂ) : mass (Flagged.bellAmplitude C) = (Cᴴ * C).trace.re := by
  rw [← Flagged.bell_overlap, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm, Complex.mul_conj]

omit [DecidableEq W] [Nonempty M] in
theorem mass_sum (C : W → Matrix M M ℂ) (β : DensityMatrix M)
    (h : ∑ w, (C w)ᴴ*C w = β.matrix) :
    ∑ w, mass (Flagged.bellAmplitude (C w)) = 1 := by
  simp_rw [mass_trace]
  rw [← Complex.re_sum, ← Matrix.trace_sum, h, β.normalized, Complex.one_re]





open scoped Kronecker







variable {I : Type*} [Fintype I] [Nonempty I]

 def uniform (I : Type*) [Fintype I] : ℝ≥0 := (Fintype.card I : ℝ≥0)⁻¹

 theorem uniform_normalized : ∑ _ : I, Nonadditivity.FourierRecord.uniform I = 1 := by simp [Nonadditivity.FourierRecord.uniform, Fintype.card_ne_zero]

 def ensembleUniform (s : I → QIT.State D) : QIT.Ensemble I D :=
  ⟨fun _ => Nonadditivity.FourierRecord.uniform I, Nonadditivity.FourierRecord.uniform_normalized, s⟩





















/-- The actual memory marginal after tracing out residual coordinates. -/
def memory {R : Type*} [Fintype R] [DecidableEq R] (b : DensityMatrix (M×R)) : DensityMatrix M :=
  ⟨QIT.partialTraceB b.matrix, QIT.partialTraceB_posSemidef b.positive,
    (QIT.partialTraceB_trace b.matrix).trans b.normalized⟩







end Nonadditivity.FourierRecord


