-- Prove2me | solution 1 for Nonadditivity.SMUniformRows.weighted_tested_fiber
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:58.160461+00:00
-- url     : https://prove2.me/submissions/5d66ae27-3ed7-43fd-a9f5-81d375208346

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_cb.hex_e1.Def_CapacityGap_SMUniformRowsQuantum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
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
import Theorems.hex_09.hex_76.Thm_Nonadditivity_PosteriorEntropy_weighted_posterior
import Theorems.hex_d1.hex_9e.Thm_Nonadditivity_WeightedNode_one_node

/-! Exact chain rule and error bookkeeping at each node of a cq word
ensemble, including answers of probability zero. -/
noncomputable section
namespace Nonadditivity.PosteriorEntropy
open Entropy Channels TreeBudget
open scoped Matrix ComplexOrder
variable {X Y d : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype d] [DecidableEq d] [Nonempty d]





variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → DensityMatrix d)











omit [DecidableEq X] in
theorem average_children (s : Finset X) (f : X → Y) (h : 0 < mass p s) :
    DensityMatrix.mixture (prob p s f) (prob_pos p hp s f) (prob_sum p s f h)
      (fun y => posterior p hp ρ (cell s f y)) = posterior p hp ρ s := by
  apply DensityMatrix.ext
  apply (smul_right_injective (Matrix d d ℂ) (show (mass p s:ℂ) ≠ 0 by exact_mod_cast h.ne'))
  simp only [DensityMatrix.mixture_matrix, Finset.smul_sum, smul_smul]
  have mul (y : Y) : (mass p s : ℂ) * (prob p s f y : ℂ) = mass p (cell s f y) := by
    rw [prob, Complex.ofReal_div]
    field_simp [show (mass p s : ℂ) ≠ 0 by exact_mod_cast h.ne']
  simp only [mul, weighted_posterior, cell_sum]





omit [DecidableEq X] [Fintype Y] in
theorem weighted_probability (s : Finset X) (f : X → Y) (h : 0 < mass p s) (y : Y) :
    mass p s * prob p s f y = mass p (cell s f y) := by
  unfold prob
  field_simp [h.ne']







end Nonadditivity.PosteriorEntropy

end

/-! Physical entropy and error costs of each query on a posterior ensemble. -/
noncomputable section
namespace Nonadditivity.TreeNodes
open Entropy Channels TreeBudget PosteriorEntropy
open scoped Matrix ComplexOrder MatrixOrder
variable {X Y d : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype d] [DecidableEq d] [Nonempty d]
variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → DensityMatrix d)

omit [DecidableEq X] in
theorem weighted_accept (s : Finset X) (E : Matrix d d ℂ) :
    mass p s * ((posterior p hp ρ s).matrix * E).trace.re =
      ∑ x ∈ s, p x * ((ρ x).matrix * E).trace.re := by
  have h := congrArg (fun A : Matrix d d ℂ => (A*E).trace.re) (weighted_posterior p hp ρ s)
  simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h

omit [DecidableEq X] [AddCommGroup Y] in
theorem weighted_error (s : Finset X) (f : X → Y) (E : Y → Matrix d d ℂ) (h : 0 < mass p s) :
    mass p s * (∑ y, prob p s f y * (1-((posterior p hp ρ (cell s f y)).matrix*E y).trace.re)) =
      ∑ x ∈ s, p x * (1-((ρ x).matrix*E (f x)).trace.re) := by
  simp only [Finset.mul_sum,← mul_assoc,weighted_probability p s f h,mul_sub,mul_one,
    weighted_accept,Finset.sum_sub_distrib]
  have total : (∑ y, mass p (cell s f y)) = mass p s := cell_sum s f p
  rw [total]
  congr 1
  rw [← cell_sum s f (fun x => p x*((ρ x).matrix*E (f x)).trace.re)]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => by
    rw [(Finset.mem_filter.mp hx).2]









end Nonadditivity.TreeNodes

end

open Nonadditivity
open Nonadditivity.SMUniformRows
open Finset Entropy Channels PosteriorEntropy
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {X Y d : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] [Fintype d] [DecidableEq d] [Nonempty d]

omit [Fintype X] [DecidableEq X] in

theorem solution (ρ : X → DensityMatrix d) (s : Finset X) (f : X → Y)
    (E : Y → Matrix d d ℂ) (lo : ∀ y, 0 ≤ E y) (hi : ∀ y, E y ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (pack : ∑ y, E y ≤ H • (1 : Matrix d d ℂ)) :
    (s.card : ℝ) * (shannon (prob (fun _ => 1) s f) - Real.log H - Real.log 2)
      - (Real.log (Fintype.card Y)-Real.log H) * (∑ x ∈ s, (1-((ρ x).matrix*E (f x)).trace.re))
      ≤ fiberInformation ρ s - ∑ y, fiberInformation ρ (cell s f y) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [fiberInformation, cell]
  have masspos : 0 < TreeBudget.mass (fun _ => (1 : ℝ)) s := by
    simp only [TreeBudget.mass,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hs.card_pos
  have countMass (u : Finset X) : TreeBudget.mass (fun _ => (1:ℝ)) u = u.card := by simp [TreeBudget.mass]
  have node := WeightedNode.one_node _ (prob_pos _ (fun _ => zero_le_one) s f)
    (prob_sum _ _ _ masspos) (fun y => posterior _ (fun _ => zero_le_one) ρ (cell s f y))
    E lo hi H hH pack
  dsimp only at node
  rw [average_children _ _ _ _ _ masspos] at node
  have scaled := mul_le_mul_of_nonneg_left node masspos.le
  have he := TreeNodes.weighted_error _ (fun _ => zero_le_one) ρ s f E masspos
  have children := show TreeBudget.mass (fun _ => (1 : ℝ)) s *
      (∑ y, prob (fun _ => 1) s f y * (posterior _ (fun _ => zero_le_one) ρ (cell s f y)).vonNeumann)
      = ∑ y, (cell s f y).card * (posterior _ (fun _ => zero_le_one) ρ (cell s f y)).vonNeumann by
    simp only [Finset.mul_sum, ← mul_assoc, weighted_probability _ s f masspos]
    simp only [countMass]
  simp only [countMass, one_mul, Finset.sum_sub_distrib] at he
  simp only [countMass] at children scaled
  simp only [fiberInformation, Finset.sum_sub_distrib, cell_sum]
  linarith only [scaled,children,congrArg (· * (Real.log (Fintype.card Y)-Real.log H)) he]
