-- Prove2me | solution 1 for Nonadditivity.AxisReadout.normalized
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:27:36.953279+00:00
-- url     : https://prove2.me/submissions/a1a71050-8bef-43d9-ad6f-c62e99ee3253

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
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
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
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
import Mathlib.LinearAlgebra.Projection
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
import Theorems.hex_bd.hex_39.Thm_Nonadditivity_AxisSpectrum_mul_projection
import Theorems.hex_33.hex_ab.Thm_Nonadditivity_AxisSpectrum_shift
import Theorems.hex_7b.hex_ee.Thm_Nonadditivity_FourierRecord_weighted_ket
import Theorems.hex_46.hex_39.Thm_Nonadditivity_ShiftTests_shift_readout

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]










theorem spectral_weights (a : DensityMatrix d) : spectral (basis a) a.weights = a.matrix :=
  a.positive.isHermitian.spectral_theorem.symm

theorem spectral_psd (U : unitary (Mat d)) (f : d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (spectral U f).PosSemidef := by
  unfold spectral
  rw [Unitary.conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ) ≤ (f i : ℂ)
  exact_mod_cast hf i

theorem root_psd (a : DensityMatrix d) : (root a).PosSemidef :=
  spectral_psd _ _ (fun _ => Real.sqrt_nonneg _)

theorem root_sq (a : DensityMatrix d) : root a * root a = a.matrix := by
  unfold root spectral
  rw [← map_mul, Matrix.diagonal_mul_diagonal, ← spectral_weights a]
  apply congrArg (Unitary.conjStarAlgAut ℂ _ _)
  congr 1
  funext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (a.weights_nonneg i)]
































theorem root_eq_cfc (a : DensityMatrix d) : root a = CFC.sqrt a.matrix := by
  have h := CFC.sqrt_mul_self (root a) (root_psd a).nonneg
  rw [root_sq] at h
  exact h.symm















end Nonadditivity.Affinity

end

/-! Spectral projections for a nonzero cyclic residual Weyl axis. -/
noncomputable section
namespace Nonadditivity.AxisSpectrum
open CoreTensor
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V R : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq V] [Fintype R] [DecidableEq R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)















theorem trace_projection (hv : v ≠ 0) (x : ZMod p) :
    (projection B X v x).trace=(p:ℂ)⁻¹ * Fintype.card R := by
  simp only [projection,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,X.trace,smul_eq_zero,hv,
    or_false,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp [coeff]









end Nonadditivity.AxisSpectrum

end

/-! Operator normalization and bipartite marginals for the vectorized
coefficients of the square root of a physical state. -/
noncomputable section
namespace Nonadditivity.FourierRecord
open Entropy Channels QIT
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate NNReal
variable {D W M : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Nonempty M]




































open scoped Kronecker



omit [DecidableEq D] [Nonempty D] in
private theorem rankOne_trace (v : D → ℂ) (E : CMatrix D) :
    (QIT.rankOneMatrix v * E).trace = ∑ i, star (v i) * (E *ᵥ v) i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, QIT.rankOneMatrix_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq W] in
/-- The word-weighted measurement of the normalized memory states equals
the quadratic form of the raw coefficient amplitudes. This turns the
shift-readout trace identity into an actual Born acceptance probability. -/
theorem born_average (v : W → D → ℂ) (E : W → CMatrix D) :
    (∑ w, mass (v w) * ((ket (v w)).matrix * E w).trace.re) =
      (∑ w, ∑ i, star (v w i) * (E w *ᵥ v w) i).re := by
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hh := congrArg (fun A : CMatrix D => (A * E w).trace.re) (weighted_ket (v w))
  simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, rankOne_trace] using hh

variable {I : Type*} [Fintype I] [Nonempty I]

































omit [DecidableEq W] in
/-- Multiplying the normalized shift-test Born probability by H recovers
the raw Fourier quadratic form. This identity applies to each query and
to each mask with its own operators. -/
theorem normalized_shift_test {X : Type*} [Fintype X] [AddCommGroup X]
    (C : W → CMatrix M) (E : X → CMatrix M) (s : W → X) (H : ℝ) (hH : 0 < H) :
    H*(∑ w, mass (Flagged.bellAmplitude (C w)) *
      ((ket (Flagged.bellAmplitude (C w))).matrix * (H⁻¹ • ShiftTests.shiftTest E (s w))).trace.re) =
      (∑ w, ∑ i, star (Flagged.bellAmplitude (C w) i) *
        (ShiftTests.shiftTest E (s w) *ᵥ Flagged.bellAmplitude (C w)) i).re := by
  rw [← born_average (fun w => Flagged.bellAmplitude (C w)) (fun w => ShiftTests.shiftTest E (s w)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp

end Nonadditivity.FourierRecord

end

/-! Normalized measurement identity for every fresh coordinate of the physical Fourier record. -/
noncomputable section
namespace Nonadditivity.AxisReadout
open QIT CoreTensor Entropy FourierRecord AxisSpectrum
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {M R V : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype M] [DecidableEq M] [Nonempty M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt)
  (U : Submodule (ZMod p) V) (v : V)

omit [Fintype V] [DecidableEq V] in
private theorem fresh (hv : v∉U) (u w : U) (j : ZMod p) (h : -u.val+w.val+j • v=0) : u=w := by
  have hmem : j • v ∈ U := by
    have e : j • v = u.val-w.val := by abel_nf at *; grind
    rw [e]
    exact U.sub_mem u.property w.property
  have hj : j=0 := by by_contra hn; exact hv ((U.smul_mem_iff hn).mp hmem)
  simp only [hj,zero_smul,add_zero] at h
  exact Subtype.ext (neg_add_eq_zero.mp h)



end Nonadditivity.AxisReadout

end

/-! Normalized measurement identity for every fresh coordinate of the physical Fourier record. -/

open Nonadditivity
open Nonadditivity.AxisReadout
open QIT CoreTensor Entropy FourierRecord AxisSpectrum
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {M R V : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype M] [DecidableEq M] [Nonempty M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt)
  (U : Submodule (ZMod p) V) (v : V)
include ha

theorem solution (h₂ : (2:ZMod p)≠0) (hv : v∉U) (b : DensityMatrix (M×R))
    (C : U → CMatrix M) (E : ZMod p → CMatrix M)
    (heq : (∑ u,C u ⊗ₖ X.W u.val) = ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b)
    (hE : ∀ x,(E x).IsHermitian) (P : CMatrix (M×R)) (hP : P = ∑ x,E x ⊗ₖ projection B X v x)
    (H : ℝ) (hH : 0<H) :
    H*(∑ w, mass (Flagged.bellAmplitude (C w)) * ((ket (Flagged.bellAmplitude (C w))).matrix *
      (H⁻¹ • ShiftTests.shiftTest E (B v w.val))).trace.re) =
      p*(P*CFC.sqrt b.matrix*P*CFC.sqrt b.matrix).trace.re := by
  let W (u : V) : unitary (CMatrix R) := ⟨X.W u,WeylBasis.unitary B X.W ha X.mul X.adjoint X.zero u⟩
  have h := ShiftTests.shift_readout W (fun u w => ZMod.stdAddChar (B u w/2)) X.mul (fun u => (X.adjoint u).symm)
    (fun u hu => by change (X.W u).trace=0; simp [X.trace,hu]) Subtype.val (fun j : ZMod p => j • v)
    (fresh U v hv) (projection B X v) coeff (fun _ => rfl) (fun u : U => B v u.val)
    ((p:ℂ)⁻¹*Fintype.card R) (fun w x => shift B X ha v h₂ w.val x) (mul_projection B X ha v)
    (trace_projection B X v (fun h => hv (h ▸ U.zero_mem))) C E hE
  dsimp only [W] at h
  rw [←hP,heq] at h
  simp only [Matrix.conjTranspose_smul,(Affinity.root_psd b).isHermitian.eq,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,
    smul_eq_mul,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
  have ht : (Affinity.root b*P*Affinity.root b*P).trace=(P*Affinity.root b*P*Affinity.root b).trace := by
    rw [Matrix.trace_mul_comm (Affinity.root b*P*Affinity.root b) P]
    simp only [Matrix.mul_assoc]
  rw [ht] at h
  have rankRe : (p:ℂ)⁻¹*Fintype.card R = (((p:ℝ)⁻¹*Fintype.card R:ℝ):ℂ) := by push_cast; rfl
  rw [rankRe] at h
  have hr := congrArg Complex.re h
  rw [normalized_shift_test C E _ H hH,←Affinity.root_eq_cfc]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  have hp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  field_simp [hp] at hr
  exact hr.symm.trans (mul_comm _ _)
