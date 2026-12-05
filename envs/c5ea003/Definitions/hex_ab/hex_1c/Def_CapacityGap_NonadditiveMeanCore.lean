-- Prove2me | Definitions.hex_ab.hex_1c.Def_CapacityGap_NonadditiveMeanCore
-- name    : CapacityGap_NonadditiveMeanCore
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:11:58.75321+00:00
-- url     : https://prove2.me/theorems/ab1c1565-0252-569c-93a4-ee453e4af106
-- title:
--   Completing coordinate masks when the hypothesis bounds only the expected
-- statement:
--   Completing coordinate masks when the hypothesis bounds only the expected
--   dimension of the radical of a one-use mask. The same completion rule is
--   used at every blocklength.
--
--   Number of coordinates added to a mask. Expected completion cost is exactly additive over copies, with no pointwise upper bound on the costs. Under the manuscript's one-use mean-radical hypothesis, a single rule gives nonsingular coordinate cores and expected total cost at most `n * √m` for every blocklength `n`.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/NonadditiveMeanCore.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_6e.hex_d0.Def_CapacityGap_BlockAveraging
import Definitions.hex_44.hex_48.Def_CapacityGap_LocalChart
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

/-! Completing coordinate masks when the hypothesis bounds only the expected
dimension of the radical of a one-use mask. The same completion rule is
used at every blocklength. -/
noncomputable section
namespace Nonadditivity.NonadditiveMeanCore
open Finset MaskDerivative
open scoped Classical MatrixOrder ComplexOrder

/-- Number of coordinates added to a mask. -/
def added {m : ℕ} (C : (Fin m → Bool) → Finset (Fin m)) (b : Fin m → Bool) : ℝ :=
  ((C b).card - (Collision.trueSites b).card : ℕ)

/-- Expected completion cost is exactly additive over copies, with no
pointwise upper bound on the costs. -/
theorem block_mean {m : ℕ} (C : (Fin m → Bool) → Finset (Fin m))
    (inc : ∀ b, Collision.trueSites b ⊆ C b) (n : ℕ) (l : ℝ) :
    mean (added (LocalChart.complete (n := n) C)) l = n * mean (added C) l := by
  have point (b : Fin (n*m) → Bool) :
      added (LocalChart.complete C) b = ∑ j, added C (LocalChart.sectionMask b j) := by
    have card : (Collision.trueSites b).card =
        ∑ j, (Collision.trueSites (LocalChart.sectionMask b j)).card :=
      LocalChart.count_blocks (fun i => b i = true)
    unfold added
    rw [Nat.cast_sub (card_le_card (LocalChart.contains inc b)), LocalChart.complete_card, card]
    simp_rw [Nat.cast_sub (card_le_card (inc _))]
    push_cast
    rw [sum_sub_distrib]
  have commute (f : Fin n → (Fin (n*m) → Bool) → ℝ) :
      mean (fun b => ∑ j, f j b) l = ∑ j, mean (f j) l := by
    simp only [mean, mul_sum]
    rw [sum_comm]
  rw [show added (LocalChart.complete (n := n) C) =
      (fun b => ∑ j, added C (LocalChart.sectionMask b j)) from funext point, commute]
  change (∑ j, mean (fun b => added C (BlockAveraging.rows n m b j)) l) = _
  simp only [BlockAveraging.marginal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem mean_mono {m : ℕ} {l : ℝ} (hl : l ∈ Set.Icc 0 1)
    {f g : (Fin m → Bool) → ℝ} (h : ∀ b, f b ≤ g b) : mean f l ≤ mean g l :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (prod_nonneg fun i _ => by
    cases b i <;> simp [bit, hl.1, sub_nonneg.mpr hl.2])

/-- Under the manuscript's one-use mean-radical hypothesis, a single rule
gives nonsingular coordinate cores and expected total cost at most
`n * √m` for every blocklength `n`. -/
theorem complete_of_mean {m : ℕ} {K : Type*} [Field K]
    (B : LinearMap.BilinForm K (Fin m → K)) (hB : B.IsRefl) (hn : B.SeparatingLeft)
    {l : ℝ} (hl : l ∈ Set.Icc 0 1)
    (hmean : mean (fun b => (Module.finrank K (CoreCompletion.radical B
      (CoreCompletion.maskSpan (Pi.basisFun K (Fin m)) (Collision.trueSites b))) : ℝ)) l ≤
        Real.sqrt m) :
    ∃ C : (Fin m → Bool) → Finset (Fin m), (∀ b, Collision.trueSites b ⊆ C b) ∧
      (∀ b, CoreCompletion.radical B (CoreCompletion.maskSpan (Pi.basisFun K (Fin m)) (C b)) = ⊥) ∧
      (∀ n : ℕ, mean (added (LocalChart.complete (n := n) C)) l ≤ n * Real.sqrt m) := by
  choose C inc hreg size using fun b => CoreCompletion.completeMask (Pi.basisFun K (Fin m)) B hB hn
    (Collision.trueSites b)
  refine ⟨C, inc, hreg, fun n => ?_⟩
  rw [block_mean C inc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans (mean_mono hl fun b => ?_) hmean
  unfold added
  exact_mod_cast (Nat.sub_le_of_le_add (by simpa only [Nat.add_comm] using size b))



end Nonadditivity.NonadditiveMeanCore


