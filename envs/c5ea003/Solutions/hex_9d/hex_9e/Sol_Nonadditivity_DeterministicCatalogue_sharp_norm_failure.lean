-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.sharp_norm_failure
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:17.260686+00:00
-- url     : https://prove2.me/submissions/b1bc3328-a281-4424-8899-3633152a7622

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_df.hex_fe.Def_CapacityGap_CatalogueSharpForm
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_55.hex_41.Thm_Nonadditivity_RandomMoment_fraction_large_regular_norm_grid

/-! The strengthened radial norm condition and its finite failure probability. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency
open scoped Classical Matrix.Norms.L2Operator

/-- The finite trace moment with a freely chosen multiplier. -/
theorem scaled_norm_tail {p : ℕ} [Fact p.Prime] (h κ : ℕ) {α u : ℝ}
    (ha : α ∈ Set.Icc 0 1) (hu : 0 < u) :
    (((univ.filter (fun J : Forms p (2*h) => u * (Real.sqrt (1+((p:ℝ)-1)*α^2))^(2*h)
      ≤ ‖RandomMoment.radialOperator J α‖)).card : ℝ) / Fintype.card (Forms p (2*h))) ≤
      (p:ℝ)^(2*h+4*κ^2) / u^(2*κ) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have base : 0 ≤ 1+((p:ℝ)-1)*α^2 := by positivity
  have bound := RandomMoment.fraction_large_regular_norm_grid (p:=p) h κ {α}
    (fun z hz => by obtain rfl := mem_singleton.mp hz; exact ha) u hu
  simpa only [pow_mul (Real.sqrt _) 2 h, Real.sq_sqrt base, mem_singleton, exists_eq_left,
    card_singleton, Nat.cast_one, one_mul, show (2*κ)*(2*κ)=4*κ^2 by ring] using bound



end Nonadditivity.DeterministicCatalogue

end

/-! The strengthened radial norm condition and its finite failure probability. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency
open scoped Classical Matrix.Norms.L2Operator

theorem solution {p b : ℕ} [Fact p.Prime] (even : Even b) (hb : 16 ≤ b)
    {α : ℝ} (ha : α ∈ Set.Icc 0 1) :
    (((univ.filter (fun J : Forms p b =>
      sharpNormThreshold p b α ≤ ‖RandomMoment.radialOperator J α‖)).card : ℝ) /
      Fintype.card (Forms p b)) ≤ ((p:ℝ)^(2*b))⁻¹ := by
  obtain ⟨h,rfl⟩ := even.two_dvd
  let b := 2*h
  let κ := b.sqrt
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pp : 0 < (p:ℝ) := by linarith only [hp]
  have sqrtSq := Real.sq_sqrt (Nat.cast_nonneg b)
  have sqLo : (κ:ℝ)^2 ≤ b := by exact_mod_cast Nat.sqrt_le' b
  have sqHi : (b:ℝ) < ((κ:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' b
  have lo : (κ:ℝ) ≤ Real.sqrt b := Real.le_sqrt_of_sq_le sqLo
  have hi : Real.sqrt b < (κ:ℝ)+1 :=
    (Real.sqrt_lt (Nat.cast_nonneg b) (by positivity)).mpr sqHi
  have four : 4 ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by exact_mod_cast hb)
  have cut : 3*Real.sqrt b ≤ 4*κ := by linarith only [hi,four]
  have expBound : (b:ℝ)+4*κ^2 - 4*Real.sqrt b*(2*κ) ≤ -(2*b) := by
    nlinarith only [sqrtSq, mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg κ : (0:ℝ) ≤ κ),
      mul_le_mul_of_nonneg_right cut (Real.sqrt_nonneg (b:ℝ))]
  refine (scaled_norm_tail (p:=p) h κ (u:=(p:ℝ)^(4*Real.sqrt b)) ha
    (Real.rpow_pos_of_pos pp _)).trans ?_
  change (p:ℝ)^(b+4*κ^2) / ((p:ℝ)^(4*Real.sqrt b))^(2*κ) ≤ ((p:ℝ)^(2*b))⁻¹
  rw [←Real.rpow_natCast, ←Real.rpow_mul_natCast pp.le, ←Real.rpow_sub pp,
    ←Real.rpow_natCast (p:ℝ) (2*b), ←Real.rpow_neg pp.le]
  apply Real.rpow_le_rpow_of_exponent_le hp
  push_cast
  exact expBound
