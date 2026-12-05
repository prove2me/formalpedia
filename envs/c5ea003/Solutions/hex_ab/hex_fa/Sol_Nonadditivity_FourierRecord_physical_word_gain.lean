-- Prove2me | solution 1 for Nonadditivity.FourierRecord.physical_word_gain
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:27.077283+00:00
-- url     : https://prove2.me/submissions/0dd1b18b-4a5a-4eed-9967-9c8dbcbb3591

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
import Theorems.hex_69.hex_b9.Thm_Nonadditivity_FourierRecord_marginals_from_expansion
import Theorems.hex_71.hex_37.Thm_Nonadditivity_FourierRecord_mode_mass
import Theorems.hex_10.hex_16.Thm_Nonadditivity_FourierRecord_word_gain

/-! Operator normalization and bipartite marginals for the vectorized
coefficients of the square root of a physical state. -/

open Nonadditivity
open Nonadditivity.FourierRecord
open Entropy Channels QIT
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate NNReal
variable {D W M : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Nonempty M]




































open scoped Kronecker







variable {I : Type*} [Fintype I] [Nonempty I]

theorem solution {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    (C : W → CMatrix M) (D : W → CMatrix R) (b : DensityMatrix (M × R))
    (U : I → unitary (CMatrix (M×R))) (χ : I → W → ℂ)
    (hD : ∀ v w, ((D v)ᴴ*D w).trace = if v=w then (Fintype.card R:ℂ) else 0)
    (hexp : (∑ w, C w ⊗ₖ D w) = ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b)
    (hmove : ∀ y w, (U y : CMatrix (M×R))*(C w ⊗ₖ D w)*(U y : CMatrix (M×R))ᴴ =
      χ y w • (C w ⊗ₖ D w))
    (hc : ∀ j k, ∑ y, ((Fintype.card I : ℂ)⁻¹ * χ y j * star (χ y k)) = if j=k then 1 else 0) :
    ((KrausChannel.uniformUnitary U).output b).vonNeumann - b.vonNeumann ≤
      shannon (fun w => mass (Flagged.bellAmplitude (C w))) := by
  let d₀ : ℂ := ((Real.sqrt (Fintype.card R):ℝ):ℂ)
  let F (w : W) : CMatrix (M×R) := d₀⁻¹ • (C w ⊗ₖ D w)
  have hn : d₀ ≠ 0 := by dsimp [d₀]; exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have hF : Affinity.root b = ∑ w, F w := by
    dsimp [F]; rw [← Finset.smul_sum, hexp]
    change Affinity.root b = d₀⁻¹ • d₀ • Affinity.root b
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hm (y : I) : (U y : CMatrix (M×R))*Affinity.root b*(U y : CMatrix (M×R))ᴴ = ∑ w, χ y w • F w := by
    rw [hF, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    simp only [F, Matrix.mul_smul, Matrix.smul_mul, hmove, smul_comm (d₀⁻¹) (χ y w)]
  have hmass (w : W) : mass (Flagged.bellAmplitude (F w)ᵀ) = mass (Flagged.bellAmplitude (C w)) := by
    simpa only [F, d₀, Complex.ofReal_inv] using mode_mass (C w) (D w) (by simpa using hD w w)
  have hw : ∑ w, mass (Flagged.bellAmplitude (F w)ᵀ)=1 := by
    simp_rw [hmass, mass_trace]
    rw [← Complex.re_sum, ← Matrix.trace_sum, (marginals_from_expansion C D b hD hexp).2,
      QIT.partialTraceB_trace, b.normalized, Complex.one_re]
  simpa only [hmass] using word_gain F b U χ hc hm hw
