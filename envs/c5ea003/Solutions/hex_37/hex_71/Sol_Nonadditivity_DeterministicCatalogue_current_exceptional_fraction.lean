-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.current_exceptional_fraction
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:30:39.949595+00:00
-- url     : https://prove2.me/submissions/41062365-8def-4e42-add9-3e630d025bb7

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_22.hex_fc.Def_CapacityGap_CatalogueCurrentSites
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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Sym.Card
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
import Theorems.hex_4e.hex_57.Thm_Nonadditivity_DeterministicCatalogue_current_failure_fraction
import Theorems.hex_31.hex_94.Thm_Nonadditivity_DeterministicCatalogue_exceptional_site_fraction
import Theorems.hex_1c.hex_0e.Thm_Nonadditivity_DeterministicCatalogue_wide_width_scale

/-! Placement of complete catalogues in the ambient alternating matrix.
The half-dimension `H` is used so that the padding consists of complete pairs. -/
namespace Nonadditivity.DeterministicCatalogue

open Matrix





theorem width_fits (p H : ℕ) : period p (halfWidth p H) ≤ (2*H).sqrt :=
  Nat.findGreatest_spec (P := fun h => period p h ≤ (2*H).sqrt) (m := 0) (Nat.zero_le _) (by simp [period])

theorem count_lower (p : ℕ) (hp : 3 ≤ p) (h : ℕ) : 2^h ≤ count p h := by
  induction h with
  | zero => simp [count]
  | succ h ih =>
    have hp' : p ≤ p^(2*h+1) := le_self_pow₀ (by omega) (by omega)
    have hpow : 1 ≤ p^(2*h) := Nat.one_le_pow _ _ (by omega)
    have hmul := Nat.mul_le_mul ih hpow
    rw [Nat.mul_one] at hmul
    exact (pow_succ 2 h).le.trans (Nat.mul_le_mul hmul (by omega))

theorem width_maximal {p H h : ℕ} (hp : 3 ≤ p) (hh : period p h ≤ (2*H).sqrt) :
    h ≤ halfWidth p H := by
  apply Nat.le_findGreatest (P := fun x => period p x ≤ (2*H).sqrt) _ hh
  by_cases hz : h = 0
  · simp [hz]
  · have ha : count p h ≤ period p h := by
      unfold period
      simpa using Nat.mul_le_mul_right (count p h) (show 1 ≤ 2*h by omega)
    have he := Nat.le_log_of_pow_le (b := 2) (by decide)
      ((count_lower p hp h).trans (ha.trans (hh.trans (Nat.sqrt_le_self _))))
    omega

/-- Every prescribed catalogue width eventually fits. -/
theorem width_eventually {p H h : ℕ} (hp : 3 ≤ p) (large : (period p h)^2 ≤ 2*H) :
    h ≤ halfWidth p H := width_maximal hp (Nat.le_sqrt'.2 large)















variable (p : ℕ) [Fact p.Prime]






























end Nonadditivity.DeterministicCatalogue

/-! Identify the good and exceptional coordinates in the fixed, unfiltered catalogue. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset DeterministicFrequency
open scoped Classical
variable {p H : ℕ} [Fact p.Prime]





















/-- Select the same ordered schedule at either stated threshold. -/
theorem selected_current_width (big : 336 ≤ Real.log (p:ℝ)) (size : sharpThresholdSize p ≤ 2*H) :
    2*sharpHalfWidth p ≤ 2*halfWidth p H := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have three : 3 ≤ p := by exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos pp])
  exact Nat.mul_le_mul_left 2 (width_eventually three size)





end Nonadditivity.DeterministicCatalogue

end

/-! Identify the good and exceptional coordinates in the fixed, unfiltered catalogue. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open Finset DeterministicFrequency
open scoped Classical
variable {p H : ℕ} [Fact p.Prime]

theorem solution (big : 336 ≤ Real.log (p:ℝ)) (size : sharpThresholdSize p ≤ 2*H)
    {α l : ℝ} (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    let b := 2*halfWidth p H
    0 < 2*H ∧ (currentExceptional p H α l:ℝ)/(2*H:ℕ) ≤ 9/Real.sqrt b := by
  intro b
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have three : 3 ≤ p := by exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos pp])
  have eligible := selected_current_width big size
  have wide : 400 ≤ b := (wide_width_scale big eligible).2.2
  have nonempty : 0 < halfWidth p H := by dsimp [b] at wide; omega
  have countPos : 0 < count p (halfWidth p H) := (pow_pos (by decide : 0<2) _).trans_le (count_lower p three _)
  have fit : b ≤ (2*H).sqrt := (Nat.le_mul_of_pos_right b countPos).trans (width_fits p H)
  have bpos : 0 < b := by omega
  have mpos := bpos.trans_le (fit.trans (Nat.sqrt_le_self _))
  have realPos : (0:ℝ) < (2*H:ℕ) := by exact_mod_cast mpos
  have rootPos : 0 < Real.sqrt (b:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr bpos)
  have rest := exceptional_site_fraction p H three nonempty (CurrentPasses α l)
    (current_failure_fraction big wide (even_two_mul _) ha hl)
  refine ⟨mpos,rest.trans ?_⟩
  have rle : Real.sqrt (b:ℝ) ≤ (b:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    have one : 1 ≤ (b:ℝ) := by exact_mod_cast bpos
    constructor
    · positivity
    · nlinarith only [mul_nonneg (Nat.cast_nonneg b : (0:ℝ)≤b) (sub_nonneg.mpr one)]
  have countFit : Real.sqrt (b:ℝ) ≤ ((2*H).sqrt:ℝ) := rle.trans (by exact_mod_cast fit)
  have square : ((2*H).sqrt:ℝ)^2 ≤ (2*H:ℕ) := by exact_mod_cast Nat.sqrt_le' (2*H)
  have tail : ((2*H).sqrt:ℝ)/(2*H:ℕ) ≤ 1/Real.sqrt (b:ℝ) := by
    rw [div_le_div_iff₀ realPos rootPos,one_mul]
    nlinarith only [mul_le_mul_of_nonneg_left countFit (Nat.cast_nonneg (2*H).sqrt),square]
  change 8/Real.sqrt (b:ℝ) + _ ≤ 9/Real.sqrt (b:ℝ)
  linarith only [tail,show 9/Real.sqrt (b:ℝ)=8/Real.sqrt b+1/Real.sqrt b by ring]
