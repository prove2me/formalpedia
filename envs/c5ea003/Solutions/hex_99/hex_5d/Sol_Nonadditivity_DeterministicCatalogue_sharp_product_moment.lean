-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.sharp_product_moment
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:23:50.242968+00:00
-- url     : https://prove2.me/submissions/209f9fb7-caaf-489a-ba40-36deda1b0b41

import Definitions.hex_44.hex_48.Def_CapacityGap_LocalChart
import Definitions.hex_84.hex_95.Def_Nonadditivity_AdjointPurity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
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
import Mathlib.Data.Nat.Prime.Infinite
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
import Mathlib.LinearAlgebra.Trace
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
import Theorems.hex_4b.hex_9c.Thm_Nonadditivity_DeterministicCatalogue_sharp_threshold_exp
import Theorems.hex_70.hex_e0.Thm_Nonadditivity_DeterministicEntropy_pairedTensor_norm_le
import Definitions.hex_37.hex_69.Def_Nonadditivity_HaarMomentTail
import Theorems.hex_c6.hex_f4.Thm_Nonadditivity_RandomMoment_doubled_trace_eq_regular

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

omit [Fintype d] in
/-- Opposite Weyl labels are adjoints. Any even real weight therefore gives a
Hermitian doubled operator, as required by the norm bound. -/
theorem doubled_isHermitian [AddGroup V] (w : V → ℝ) (W : V → Matrix d d ℂ)
    (hw : ∀ v, w (-v) = w v) (hW : ∀ v, W (-v) = (W v)ᴴ) :
    (∑ v, (w v : ℂ) • ((W v) ⊗ₖ (W v)ᴴ)).IsHermitian := by
  classical
  change (∑ v, (w v : ℂ) • ((W v) ⊗ₖ (W v)ᴴ))ᴴ = _
  simpa [hw, hW, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker] using
    (Equiv.sum_comp (Equiv.neg V) (fun v => (w v : ℂ) • ((W v) ⊗ₖ (W v)ᴴ)))





variable {ι : Type*} [Fintype ι] [DecidableEq ι]






section Norm

open scoped Matrix.Norms.L2Operator ComplexOrder

variable [DecidableEq d]















end Norm

end Nonadditivity.Moment

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-! # Actual trace moments control operator-norm upper tails

The matrix norm throughout is the Euclidean operator norm. The moment is
the literal (unnormalized) matrix trace. These results prove the elementary
last step of the high-moment method; they do not supply the Haar high-moment
estimate, which remains the random-matrix input.
-/

noncomputable section

namespace Nonadditivity.HaarMomentTail

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

























end Nonadditivity.HaarMomentTail

end

/-! # Moments of the finite twisted regular representation

The matrix of a shift by `v` carries phase `e_p(J(v,b))` on basis vector `b`.
Its multiplication law gives the ordered phase used in the averaged word count.
-/

noncomputable section
namespace Nonadditivity.RandomMoment
open RandomForm
open scoped BigOperators
variable {p m : ℕ}










variable [NeZero p]

















section Representation
variable {d : Type*} [Fintype d] [DecidableEq d]









end Representation















private theorem shift_star (J : Nonadditivity.RandomMoment.Form p m) (v : Nonadditivity.RandomMoment.V p m) :
    (shift J v).conjTranspose = shift J (-v) := by
  ext a b
  change star (if b = v + a then _ else _) = _
  simp only [shift, Matrix.of_apply]
  by_cases h : b = v + a
  · subst b
    have hneg : alternating J (-v) (v + a) = -alternating J v a := by
      unfold alternating
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e _
      simp only [Pi.neg_apply, Pi.add_apply]
      ring
    simp only [ite_true, neg_add_cancel_left, hneg]
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj _).symm
  · have h' : ¬ a = -v + b := by
      intro ha
      apply h
      rw [ha, add_neg_cancel_left]
    simp [h, h']

/-- The radial operator is Hermitian at every real value of its parameter. -/
theorem radialOperator_hermitian (J : Nonadditivity.RandomMoment.Form p m) (z : ℝ) : (radialOperator J z).IsHermitian := by
  unfold Matrix.IsHermitian radialOperator
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_pow, Complex.star_def,
    Complex.conj_ofReal, shift_star]
  have hwt (v : Nonadditivity.RandomMoment.V p m) : Nonadditivity.RandomMoment.wt (-v) = Nonadditivity.RandomMoment.wt v := by simp [Nonadditivity.RandomMoment.wt]
  change (∑ v : Nonadditivity.RandomMoment.V p m, (z : ℂ)^Nonadditivity.RandomMoment.wt v • shift J (-v)) = ∑ v, (z : ℂ)^Nonadditivity.RandomMoment.wt v • shift J v
  have he := Equiv.sum_comp (Equiv.neg (Nonadditivity.RandomMoment.V p m)) (fun v => (z : ℂ)^Nonadditivity.RandomMoment.wt v • shift J v)
  simpa only [Equiv.neg_apply, hwt] using he

open scoped Matrix.Norms.L2Operator





section Physical
variable {p m : ℕ} [Fact p.Prime]
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]



private theorem trace_even_le_dim_norm {a : Type*} [Fintype a] [DecidableEq a] [Nonempty a]
    (A : Matrix a a ℂ) (h : A.IsHermitian) (b : ℕ) :
    (A^(2*b)).trace.re ≤ (Fintype.card a : ℝ) * ‖A‖^(2*b) := by
  letI : CStarAlgebra (Matrix a a ℂ) := { }
  let f : a → ℂ := fun i => (h.eigenvalues i : ℂ)
  have hn : ‖A‖ = ‖f‖ := by
    conv_lhs => rw [h.spectral_theorem]
    rw [StarAlgEquiv.norm_map, Matrix.l2_opNorm_diagonal]
    rfl
  rw [HaarMomentTail.trace_pow_re_eq_sum A h]
  calc
    _ ≤ ∑ _i : a, ‖A‖ ^ (2*b) := Finset.sum_le_sum (fun i _ => by
      have he : h.eigenvalues i ^ (2*b) = ‖f i‖^(2*b) := by simp [f, pow_mul, sq_abs]
      rw [he, hn]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm f i) _)
    _ = _ := by simp

private theorem norm_le_of_normalized_even_moments {a c : Type*}
    [Fintype a] [DecidableEq a] [Nonempty a] [Fintype c] [DecidableEq c] [Nonempty c]
    (A : Matrix a a ℂ) (B : Matrix c c ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hmom : ∀ b : ℕ, (A^(2*b)).trace / (Fintype.card a : ℂ) = (B^(2*b)).trace / (Fintype.card c : ℂ)) :
    ‖A‖ ≤ ‖B‖ := by
  have ha : (0 : ℝ) < Fintype.card a := by positivity
  have hc : (0 : ℝ) < Fintype.card c := by positivity
  have bound (b : ℕ) : ‖A‖^(2*b) ≤ (Fintype.card a : ℝ) * ‖B‖^(2*b) := by
    have he := congrArg Complex.re (hmom b)
    simp only [Complex.div_natCast_re] at he
    have hu : (A^(2*b)).trace.re / Fintype.card a ≤ ‖B‖^(2*b) := by
      rw [he]
      exact (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using trace_even_le_dim_norm B hB b)
    exact (HaarMomentTail.norm_pow_le_trace_even A hA b).trans
      (by simpa only [mul_comm] using (div_le_iff₀ ha).mp hu)
  by_contra! hlt
  obtain ⟨x, hBx, hxA⟩ := exists_between hlt
  have hx : 0 < x := (norm_nonneg B).trans_lt hBx
  have hdiv : 1 < ‖A‖ / x := (one_lt_div hx).mpr hxA
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Fintype.card a : ℝ)
    (show 1 < (‖A‖ / x)^2 by nlinarith [sq_nonneg (‖A‖ / x - 1)])
  rw [← pow_mul, div_pow, lt_div_iff₀ (pow_pos hx _)] at hk
  exact (not_lt_of_ge ((bound k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hBx.le _) ha.le))) hk

/-- For the physical doubled Weyl operators the comparison with the regular
representation is equality of operator norms. No intertwiner is postulated. -/
theorem doubled_norm_eq_regular (J : Nonadditivity.RandomMoment.Form p m) (W : Nonadditivity.RandomMoment.V p m → Matrix d d ℂ)
    (h2 : (2 : ZMod p) ≠ 0) (hzero : W 0 = 1)
    (hmul : ∀ v w, W v * W w = ZMod.stdAddChar (alternating J v w / 2) • W (v+w))
    (hadj : ∀ v, W (-v) = (W v)ᴴ)
    (htrace : ∀ v, (W v).trace = if v = 0 then (Fintype.card d : ℂ) else 0)
    (z : ℝ) :
    ‖∑ v, ((z : ℂ) ^ (Finset.univ.filter (fun i => v i ≠ 0)).card) •
      ((W v) ⊗ₖ (W v)ᴴ)‖ = ‖radialOperator J z‖ := by
  let w (v : Nonadditivity.RandomMoment.V p m) : ℝ := z ^ Nonadditivity.RandomMoment.wt v
  have hw (v : Nonadditivity.RandomMoment.V p m) : w (-v) = w v := by simp [w, Nonadditivity.RandomMoment.wt]
  have hA := Moment.doubled_isHermitian w W hw hadj
  simp only [w, Nonadditivity.RandomMoment.wt, Complex.ofReal_pow] at hA
  have hB := radialOperator_hermitian J z
  have ht := doubled_trace_eq_regular J W h2 hzero hmul hadj htrace z
  exact le_antisymm (norm_le_of_normalized_even_moments _ _ hA hB (fun b => ht (2*b)))
    (norm_le_of_normalized_even_moments _ _ hB hA (fun b => (ht (2*b)).symm))

end Physical

end Nonadditivity.RandomMoment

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

/-! The same strengthened norm controls both physical channels. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency CoreTensor BlockCoordinates
open scoped Classical Matrix Kronecker Matrix.Norms.L2Operator

variable {p b n : ℕ} [Fact p.Prime]



theorem sharp_doubled_norm {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (J : Forms p b) (X : Representation (ChartCore.matrix J).toBilin' d) (two : (2:ZMod p) ≠ 0)
    {α : ℝ} (ok : ‖RandomMoment.radialOperator J α‖ ≤ sharpNormThreshold p b α) :
    ‖∑ v, ((α:ℂ)^(univ.filter (fun i => v i ≠ 0)).card) • ((X.W v) ⊗ₖ (X.W v)ᴴ)‖ ≤
      sharpNormThreshold p b α := by
  rw [RandomMoment.doubled_norm_eq_regular J X.W two X.zero _ X.adjoint X.trace]
  · exact ok
  · intro v w; simpa only [PhysicalWeyl.alternating_eq] using X.mul v w

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]



end Nonadditivity.DeterministicCatalogue

end

/-! The same strengthened norm controls both physical channels. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency CoreTensor BlockCoordinates
open scoped Classical Matrix Kronecker Matrix.Norms.L2Operator

variable {p b n : ℕ} [Fact p.Prime]





variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem solution (J : Fin n → UpperPairs (Fin b) → ZMod p)
    (X : ∀ j, Representation (ChartCore.matrix (J j)).toBilin' d)
    (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p) (hm : 0 < b)
    (pass : ∀ j, ‖RandomMoment.radialOperator (J j) q.u‖ ≤ sharpNormThreshold p b q.u) (ρ : Entropy.DensityMatrix (Fin n → d)) :
    let Y := manyRepresentation (fun j => (ChartCore.matrix (J j)).toBilin') X
    (∑ v, q.u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*Y.W v).trace) ≤
      Real.exp (((n*b:ℕ):ℝ)*(4*Real.log p/Real.sqrt b + Real.log (1+q.k*q.u^2)/2)) := by
  intro Y
  let w (v : Fin b → ZMod p) := q.u^(univ.filter (fun i => v i ≠ 0)).card
  let C := sharpNormThreshold p b q.u
  let B j := ∑ v, (w v : ℂ) • ((X j).W v ⊗ₖ ((X j).W v)ᴴ)
  have herm (j : Fin n) : (B j).IsHermitian := Moment.doubled_isHermitian w (X j).W
    (fun v => by simp [w]) (X j).adjoint
  have bound (j : Fin n) : ‖B j‖ ≤ C := by
    simpa only [B,w,Complex.ofReal_pow] using sharp_doubled_norm (J j) (X j) two (pass j)
  have tensor := DeterministicEntropy.heterogeneous_good_moment (fun _ => w) (fun j => (X j).W)
    herm bound ρ
  let f (vs : Fin n → Fin b → ZMod p) :=
    (∏ j, w (vs j)) * Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => (X j).W (vs j))).trace
  have sumEq : (∑ v, q.u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*Y.W v).trace) =
      ∑ vs, f vs := by
    simp_rw [LocalChart.radial_weight (n:=n) (m:=b) q.u]
    exact (blocks (p:=p) n b).toEquiv.sum_comp f
  rw [sumEq]
  apply tensor.trans_eq
  rw [Fintype.card_fin,show C = _ from sharp_threshold_exp hm q.u,← Real.exp_nat_mul,q.k_eq,Nat.cast_mul]
  congr 1
  ring
