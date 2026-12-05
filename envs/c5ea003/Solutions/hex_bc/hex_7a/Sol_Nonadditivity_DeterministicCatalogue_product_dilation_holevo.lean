-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.product_dilation_holevo
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:41:51.622584+00:00
-- url     : https://prove2.me/submissions/e5978d03-8b77-46d1-b941-2aeb80f9deca

import Definitions.hex_44.hex_48.Def_CapacityGap_LocalChart
import Definitions.hex_84.hex_95.Def_Nonadditivity_AdjointPurity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_11.hex_74.Def_CapacityGap_DeterministicChannelsDilation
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
import Theorems.hex_70.hex_e0.Thm_Nonadditivity_DeterministicEntropy_pairedTensor_norm_le
import Theorems.hex_fa.hex_c4.Thm_Nonadditivity_Dilation_partner_holevo

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/








/-!
# Concrete state expectations and the adjoint-to-purity bridge

The norm on matrices in this file is the Euclidean operator norm. The
Hilbert--Schmidt length is defined by the actual matrix trace, independently
of the operator norm instance. The state expectation bound is proved from
positive semidefiniteness and trace normalization.
-/

noncomputable section

namespace Nonadditivity.AdjointPurity

open Nonadditivity.Entropy
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

















































end Nonadditivity.AdjointPurity

end

/-! # Two-copy moments for arbitrary block inputs

The first identity is the trace calculation in the proof of the uniform Weyl
moment estimate. The product identity regroups the two copies coordinatewise.
The input can be entangled across the blocks. -/

noncomputable section

open scoped Matrix Kronecker BigOperators ComplexConjugate

namespace Nonadditivity.Moment

variable {V d : Type*} [Fintype V] [Fintype d]

/-- The weighted squared Weyl coefficients are a two-copy expectation. -/
theorem twoCopy_identity (w : V → ℝ) (W : V → Matrix d d ℂ)
    (ρ : Matrix d d ℂ) (hρ : ρ.IsHermitian) :
    (∑ v, w v * Complex.normSq (ρ * W v).trace) =
      ((ρ ⊗ₖ ρ) * (∑ v, (w v : ℂ) • ((W v) ⊗ₖ (W v)ᴴ))).trace.re := by
  have adj (A : Matrix d d ℂ) : (ρ * Aᴴ).trace = conj (ρ * A).trace := by
    change (ρ * Aᴴ).trace = star (ρ * A).trace
    rw [Matrix.trace_mul_comm, ← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, hρ.eq]
  simp only [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.trace_sum,
    Matrix.trace_smul, Matrix.trace_kronecker, adj, Complex.mul_conj, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]







variable {ι : Type*} [Fintype ι] [DecidableEq ι]






section Norm

open scoped Matrix.Norms.L2Operator ComplexOrder

variable [DecidableEq d]















end Norm

end Nonadditivity.Moment

end

/-! The two-copy Weyl estimate for a list of different local forms. Each block
has its own Weyl table, and the single input density matrix is arbitrary. -/
noncomputable section
open scoped Matrix Kronecker BigOperators ComplexConjugate
namespace Nonadditivity.DeterministicEntropy

variable {ι V d : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype d]



omit [Fintype d] in
theorem regroup_local_operators (w : ι → V → ℝ) (W : ι → V → Matrix d d ℂ) :
    (∑ v : ι → V, (((∏ j, w j (v j)) : ℝ) : ℂ) •
      ((Moment.blockTensor (fun j => W j (v j))) ⊗ₖ (Moment.blockTensor (fun j => W j (v j)))ᴴ)) =
    pairedTensor (fun j => ∑ u, (w j u : ℂ) • ((W j u) ⊗ₖ (W j u)ᴴ)) := by
  classical
  ext x y : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Moment.blockTensor, pairedTensor, Matrix.of_apply,
    Complex.ofReal_prod, star_prod, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]



variable [DecidableEq d]





omit [Fintype d] [DecidableEq ι] [DecidableEq d] in
private theorem pairedTensor_star (A : ι → Matrix (d × d) (d × d) ℂ) :
    pairedTensor (fun j => star (A j)) = star (pairedTensor A) := by
  ext x y : 1
  simp [pairedTensor, star_prod]



open scoped Matrix.Norms.L2Operator ComplexOrder



/-- The weighted Weyl moment of an arbitrary joint state is bounded by the
product of the actual local doubled norms. Repeated and distinct forms may
occur in any order. -/
theorem heterogeneous_moment (w : ι → V → ℝ) (W : ι → V → Matrix d d ℂ)
    (hB : ∀ j, (∑ u, (w j u : ℂ) • ((W j u) ⊗ₖ (W j u)ᴴ)).IsHermitian)
    (ρ : Entropy.DensityMatrix (ι → d)) :
    (∑ v : ι → V, (∏ j, w j (v j)) *
      Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => W j (v j))).trace) ≤
    ∏ j, ‖∑ u, (w j u : ℂ) • ((W j u) ⊗ₖ (W j u)ᴴ)‖ := by
  let B j := ∑ u, (w j u : ℂ) • ((W j u) ⊗ₖ (W j u)ᴴ)
  rw [Moment.twoCopy_identity _ _ _ ρ.positive.isHermitian, regroup_local_operators]
  refine le_trans ?_ (pairedTensor_norm_le B hB)
  apply AdjointPurity.state_expectation_re_le_opNorm (ρ.tensor ρ)
  change star (pairedTensor B) = pairedTensor B
  rw [← pairedTensor_star]
  exact congrArg pairedTensor (funext fun j => (hB j).eq)

/-- A uniform local good-form norm budget lifts to every finite list in one
step, with the overhead additive in the total number of coordinates. -/
theorem heterogeneous_good_moment {C : ℝ} (w : ι → V → ℝ) (W : ι → V → Matrix d d ℂ)
    (hB : ∀ j, (∑ u, (w j u : ℂ) • ((W j u) ⊗ₖ (W j u)ᴴ)).IsHermitian)
    (good : ∀ j, ‖∑ u, (w j u : ℂ) • ((W j u) ⊗ₖ (W j u)ᴴ)‖ ≤ C)
    (ρ : Entropy.DensityMatrix (ι → d)) :
    (∑ v : ι → V, (∏ j, w j (v j)) *
      Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => W j (v j))).trace) ≤ C^Fintype.card ι := by
  simpa only [Finset.prod_const, Finset.card_univ] using (heterogeneous_moment w W hB ρ).trans
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => good j))

end Nonadditivity.DeterministicEntropy

end

/-! The local tests on all tensor powers of a single finite symplectic chart. -/
noncomputable section
universe u
namespace Nonadditivity.LocalChart
open Entropy CoreTensor BlockCoordinates Filter
open scoped Matrix MatrixOrder ComplexOrder Topology Classical





/-- Tensor-product exponents in the radial inequality give exactly the
physical weight of the global mask, including at z=0. -/
theorem radial_weight {p n m : ℕ} [Fact p.Prime] (z : ℝ) (y : Fin (n*m) → ZMod p) :
    z^(Finset.univ.filter (fun i => y i ≠ 0)).card =
      ∏ j : Fin n, z^(Finset.univ.filter (fun i => blocks n m y j i ≠ 0)).card := by
  rw [Finset.prod_pow_eq_pow_sum,count_blocks]
  rfl

variable {p g : ℕ} [Fact p.Prime] {d : Type u} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "chartDim" => (2*g^2)
local notation "V" => (Fin chartDim → ZMod p)






















namespace Chart

variable (A : Chart p g)










end Chart
















end Nonadditivity.LocalChart

end

/-! Dilation-channel upper bound for heterogeneous Weyl blocks. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open Finset PhysicalSprinkling BlockCoordinates
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {p m n h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]

theorem solution [Nonempty d] (S : Fin n → System p m d)
    (hh : 0 < h) (hhp : h ≤ p) (radius : ℝ) :
    let u := ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))
    let w := fun v : Fin m → ZMod p => u ^ (univ.filter (fun i => v i ≠ 0)).card
    let B := fun j => ∑ v, (w v : ℂ) • ((S j).W v ⊗ₖ ((S j).W v)ᴴ)
    (∀ j, (B j).IsHermitian) → (∀ j, ‖B j‖ ≤ Real.exp radius) →
      (Dilation.partner hh (productSystem S).U).holevo ≤ (n : ℝ) * radius := by
  intro u w B herm good
  apply Dilation.partner_holevo hh hhp
  intro ρ
  let f (vs : Fin n → Fin m → ZMod p) :=
    (∏ j, w (vs j)) * Complex.normSq
      (ρ.matrix * Moment.blockTensor (fun j => (S j).W (vs j))).trace
  have eq : (∑ v, u ^ (univ.filter (fun i => v i ≠ 0)).card *
      Complex.normSq (ρ.matrix * (productSystem S).W v).trace) = ∑ vs, f vs := by
    simp_rw [LocalChart.radial_weight (n := n) (m := m) u]
    exact (blocks (p := p) n m).toEquiv.sum_comp f
  change _ ≤ _
  rw [eq]
  have bound := DeterministicEntropy.heterogeneous_good_moment (fun _ => w) (fun j => (S j).W)
    herm good ρ
  simpa only [Fintype.card_fin, Real.exp_nat_mul] using bound
