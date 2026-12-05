-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.current_failure_fraction
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:29:54.860866+00:00
-- url     : https://prove2.me/submissions/878d0e1f-8b57-4c20-9204-2aa18228b2b4

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Sym.Card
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
import Theorems.hex_4e.hex_d8.Thm_Nonadditivity_DeterministicCatalogue_current_unconditioned_failure
import Theorems.hex_74.hex_f9.Thm_Nonadditivity_NonadditiveForm_singular_fraction

/-! Count the union of the norm, mask-completion and list failures under
conditioning on nonsingularity. The application supplies the norm tail. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency
open scoped Classical Matrix.Norms.L2Operator

theorem solution {p b : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (large : 400 ≤ b) (even : Even b) {α l : ℝ} (ha : α ∈ Set.Icc 0 1)
    (hl : l ∈ Set.Icc 0 1) :
    let N := (ChartCore.singular (ZMod p) b)ᶜ
    (((N.filter (fun J => ¬CurrentPasses α l J)).card:ℝ)/N.card) ≤ 8/Real.sqrt b := by
  intro N
  let total : ℝ := Fintype.card (Forms p b)
  have totalpos : 0 < total := by dsimp [total]; positivity
  have ppos : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have huge : 3 ≤ (p:ℝ) := by linarith only [big,Real.log_le_sub_one_of_pos ppos]
  have bpos : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have two := odd_characteristic big
  let bad := N.filter (fun J => ¬CurrentPasses α l J)
  have sub : bad ⊆ univ.filter (fun J => ¬CurrentPasses α l J) := filter_subset_filter _ (subset_univ _)
  have sumFrac : (bad.card:ℝ)/total ≤ 3*(b:ℝ)⁻¹ :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) totalpos.le).trans
      (current_unconditioned_failure big large even ha hl)
  have nons : 1/2 ≤ (N.card:ℝ)/total := by
    have singular := NonadditiveForm.singular_fraction (show 0 < b by omega) even two
    have phalf : (p:ℝ)/((p:ℝ)^2-1) ≤ 1/2 := by
      apply (div_le_iff₀ (by nlinarith only [sq_nonneg ((p:ℝ)-2),huge])).2
      nlinarith only [sq_nonneg ((p:ℝ)-2),huge]
    have H := singular.trans phalf
    change _ / total ≤ _ at H
    simp only [N,card_compl,Nat.cast_sub (card_le_univ _)]
    change 1/2 ≤ (total-_) / total
    rw [sub_div,div_self totalpos.ne']
    linarith
  have half := (le_div_iff₀ totalpos).mp nons
  have Npos : 0 < (N.card:ℝ) := by linarith
  change (bad.card:ℝ) / N.card ≤ _
  apply le_trans _ (show 6*(b:ℝ)⁻¹ ≤ 8 / Real.sqrt b from ?_)
  · apply (div_le_iff₀ Npos).2
    have H := (div_le_iff₀ totalpos).mp sumFrac
    have K := mul_le_mul_of_nonneg_left half (by positivity : (0:ℝ) ≤ 6*(b:ℝ)⁻¹)
    linarith only [K,H]
  · have sqrtB : Real.sqrt b ≤ b := by
      apply (Real.sqrt_le_iff).2
      have one : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      exact ⟨bpos.le, by simpa [pow_two] using mul_le_mul_of_nonneg_right one bpos.le⟩
    rw [div_eq_mul_inv]
    have := inv_anti₀ (Real.sqrt_pos.2 bpos) sqrtB
    nlinarith only [this, inv_pos.mpr (Real.sqrt_pos.2 bpos)]
