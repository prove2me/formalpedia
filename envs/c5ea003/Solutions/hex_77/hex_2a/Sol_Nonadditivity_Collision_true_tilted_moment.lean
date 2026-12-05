-- Prove2me | solution 1 for Nonadditivity.Collision.true_tilted_moment
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:19:38.523726+00:00
-- url     : https://prove2.me/submissions/43757241-cc59-43b4-8e55-c7dd54e4d603

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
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
import Theorems.hex_6e.hex_e8.Thm_Nonadditivity_Collision_exterior_bernoulli
import Theorems.hex_01.hex_7e.Thm_Nonadditivity_Collision_tilted_completion
import Theorems.hex_1e.hex_01.Thm_Nonadditivity_MaskDerivative_mean_union

/-! The physical sandwiched collision trace in the conditional entropy bound. -/

open Nonadditivity
open Nonadditivity.Collision
open Channels Filter
open scoped Matrix MatrixOrder ComplexOrder Topology

theorem solution {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Entropy.DensityMatrix d) (C : (Fin m → Bool) → Finset (Fin m))
    (r : (Fin m → Bool) → ℕ) (e : ∀ b, Fin (r b) ≃ {i : Fin m // i ∉ C b})
    (hC : ∀ b, trueSites b ⊆ C b) {D K l s : ℝ} (hD : 0 ≤ D) (hK : 1 ≤ K)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑ b : Fin m → Bool, Tilt.maskMass l b *
      (Real.exp (completionShift p K (trueSites b) (C b))*exteriorMoment U ρ (C b) (e b) D K s)) ≤
      (∑ x : Fin m → Bool, Tilt.maskMass (l+(1-l)*s) x *
        (K⁻¹ ^ (trueSites x).card*(D*((MaskAction.conditionalChannel x U).output ρ).purity))) := by
  classical
  let f (x : Fin m → Bool) := K⁻¹ ^ (trueSites x).card*(D*((MaskAction.conditionalChannel x U).output ρ).purity)
  have union := MaskDerivative.mean_union f l s
  change (∑ b : Fin m → Bool, Tilt.maskMass l b * ∑ a : Fin m → Bool, Tilt.maskMass s a*f (fun i => b i || a i)) =
      ∑ x : Fin m → Bool, Tilt.maskMass (l+(1-l)*s) x * f x at union
  rw [← union]
  have pos {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (b : Fin m → Bool) : 0 ≤ Tilt.maskMass t b :=
    Finset.prod_nonneg (fun j _ => by cases b j <;> simp [ht,ht1])
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_left _ (pos hl hl1 b)
  let lift (a : Fin m → Bool) := fun j : Fin (r b) => a ((e b) j).val
  let val (z : Fin (r b) → Bool) := K⁻¹^(trueSites z).card *
    (D*((MaskAction.conditionalChannel (ExteriorTwirl.liftMask (C b) (e b) z) U).output ρ).purity)
  have marginal : exteriorMoment U ρ (C b) (e b) D K s = ∑ a, Tilt.maskMass s a*val (lift a) :=
    (exterior_bernoulli (C b) (e b) s val).symm
  rw [marginal,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pos hs hs1 a)
  have card : (trueSites (lift a)).card = (trueSites a \ C b).card := by
    refine Finset.card_bij' (fun i _ => ((e b) i).val) (fun i hi => (e b).symm ⟨i,(Finset.mem_sdiff.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_sdiff.mpr ⟨by simpa [trueSites,lift] using hi,((e b) i).property⟩
    · intro i hi
      simpa [trueSites,lift] using (Finset.mem_sdiff.mp hi).1
    · intro i hi
      simp
    · intro i hi
      simp
  have m1 : ExteriorTwirl.liftMask (C b) (e b) (lift a) =
      (fun i => decide (i ∈ trueSites a ∪ C b)) := by
    ext i
    by_cases hi : i ∈ C b <;> simp [ExteriorTwirl.liftMask,trueSites,lift,hi]
  have m2 : (fun i => b i || a i) = (fun i => decide (i ∈ trueSites a ∪ trueSites b)) := by
    ext i
    cases hb : b i <;> cases ha : a i <;> simp [trueSites,hb,ha]
  have sites : trueSites (fun i => b i || a i) = trueSites a ∪ trueSites b := by
    ext i
    cases hb : b i <;> cases ha : a i <;> simp [trueSites,hb,ha]
  have step := tilted_completion U hm ρ (hC b) (trueSites a) hD hK
  change Real.exp _*(K⁻¹^_ * (D*((MaskAction.conditionalChannel _ U).output ρ).purity)) ≤ f _
  dsimp only [f]
  rw [card,m1,sites,m2]
  exact step
