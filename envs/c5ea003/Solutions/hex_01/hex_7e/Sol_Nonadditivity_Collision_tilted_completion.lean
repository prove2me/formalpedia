-- Prove2me | solution 1 for Nonadditivity.Collision.tilted_completion
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:15:44.590181+00:00
-- url     : https://prove2.me/submissions/0b93ba57-0cb5-4a38-98c3-cce03cc36fa9

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_fb.hex_da.Def_CapacityGap_CollisionAffinity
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
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_14.hex_b7.Thm_Nonadditivity_Collision_completion_purity_cost

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/









/-!
# Entropy and purity components of `nonadditivity.tex`

The results in the first sections are unconditional statements about finite
probability distributions and complex positive semidefinite matrices. Entropies
use natural logarithms. Divide by `Real.log 2` to obtain the paper's convention.

The Bell weight computation proves the Shannon entropy of the actual list of
weights. It does not claim to prove the quantum mixture entropy inequality,
the complementary-output entropy identity, or the Weyl extension theorem.
-/

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section















/-! ## Actual finite quantum density matrices -/





















































/-! ## Bell-mixture weights (the classical component of Lemma `bell`) -/









/-! ## The actual Bell-vector unitary identity -/







end

end Nonadditivity.Entropy

/-! The physical sandwiched collision trace in the conditional entropy bound. -/

open Nonadditivity
open Nonadditivity.Collision
open Channels Filter
open scoped Matrix MatrixOrder ComplexOrder Topology

theorem solution {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Entropy.DensityMatrix d) {T C : Finset (Fin m)} (hTC : T ⊆ C) (A : Finset (Fin m))
    {D K : ℝ} (hD : 0 ≤ D) (hK : 1 ≤ K) :
    Real.exp (completionShift p K T C) *
      (K⁻¹ ^ (A \ C).card * (D*(coreState U ρ (A ∪ C)).purity)) ≤
        K⁻¹ ^ (A ∪ T).card * (D*(coreState U ρ (A ∪ T)).purity) := by
  let n := C.card-T.card
  have hp : (1:ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hpp : (0:ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have s1 := Finset.card_sdiff_add_card A C
  have s2 := Finset.card_sdiff_add_card A T
  have s3 : (A \ C).card ≤ (A \ T).card := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl A) hTC)
  have s4 := Finset.card_le_card hTC
  have hsub : A ∪ T ⊆ A ∪ C := Finset.union_subset_union_right hTC
  have d1 : (A∪C).card - (A∪T).card ≤ n := by dsimp [n]; omega
  have d2 : (A∪T).card ≤ T.card + n + (A \ C).card := by
    have h := Finset.card_le_card hsub
    dsimp [n]; omega
  have score (L : Finset (Fin m)) : maskScore U ρ.matrix L = (coreState U ρ L).purity :=
    congrArg Complex.re (coreState U ρ L).trace_square_eq_purity
  have upper := completion_purity_cost U hm ρ.matrix ρ.positive hsub
  simp_rw [score] at upper
  have factor : Real.exp (completionShift p K T C)*K⁻¹ ^ (A \ C).card * (p:ℝ)^n =
      K⁻¹^(T.card+n+(A \ C).card) := by
    have eq : completionShift p K T C = -((T.card:ℝ)*Real.log K + (n:ℝ)*Real.log ((p:ℝ)*K)) := by
      dsimp [completionShift,n]; ring
    rw [eq,Real.exp_neg,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,
      Real.exp_log hk,Real.exp_log (mul_pos hpp hk),mul_pow]
    simp only [pow_add,inv_pow,mul_inv_rev]
    field_simp [hpp.ne',hk.ne']
  have g := upper.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp d1) (coreState U ρ (A ∪ T)).purity_pos.le)
  calc
    _ ≤ Real.exp (completionShift p K T C) * (K⁻¹ ^ (A \ C).card*(D*((p:ℝ)^n*(coreState U ρ (A ∪ T)).purity))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g hD)
        (pow_nonneg (inv_nonneg.mpr hk.le) _)) (Real.exp_pos _).le
    _ = K⁻¹^(T.card+n+(A \ C).card)*(D*(coreState U ρ (A ∪ T)).purity) := by rw [←factor]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (inv_nonneg.mpr hk.le) (inv_le_one_of_one_le₀ hK) d2)
      (mul_nonneg hD (coreState U ρ (A∪T)).purity_pos.le)
