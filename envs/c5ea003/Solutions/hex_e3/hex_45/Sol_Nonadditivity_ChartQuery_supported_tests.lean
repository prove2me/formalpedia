-- Prove2me | solution 1 for Nonadditivity.ChartQuery.supported_tests
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:28:21.105356+00:00
-- url     : https://prove2.me/submissions/def2b34e-70c9-4e86-90d6-3a3bbcbc0922

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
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
import Theorems.hex_3d.hex_c7.Thm_Nonadditivity_AxisBlocks_expand_blocks
import Theorems.hex_3d.hex_ef.Thm_Nonadditivity_AxisBlocks_packing
import Theorems.hex_85.hex_fa.Thm_Nonadditivity_AxisReadout_normalized
import Theorems.hex_bd.hex_39.Thm_Nonadditivity_AxisSpectrum_mul_projection
import Theorems.hex_bf.hex_4b.Thm_Nonadditivity_ChartRecord_retained_expectation
import Theorems.hex_b5.hex_79.Thm_Nonadditivity_ResidualTwirl_twirl_mem
import Theorems.hex_5d.hex_1d.Thm_Nonadditivity_ShiftTests_shift_test_packing

namespace Nonadditivity.FineWindow
end Nonadditivity.FineWindow

namespace Nonadditivity.MeanAcceptance
end Nonadditivity.MeanAcceptance

/-! Spectral projections for a nonzero cyclic residual Weyl axis. -/
noncomputable section
namespace Nonadditivity.AxisSpectrum
open CoreTensor
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V R : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq V] [Fintype R] [DecidableEq R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)





private theorem sum_char (k : ZMod p) :
    ∑ j : ZMod p, ZMod.stdAddChar (k*j) = if k=0 then (p:ℂ) else 0 := by
  by_cases h : k=0
  · simp [h]
  · rw [if_neg h]
    let ψ := ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.mulLeft k)
    change ∑ j : ZMod p, ψ j=0
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro hz
    apply h
    apply ZMod.injective_stdAddChar
    have he : ψ 1=1 := by simp [hz]
    simpa [ψ] using he







/-- The spectral projections sum to identity, also on a multiple-copy
realization of the cyclic Weyl action. -/
theorem sum_projection : ∑ x, projection B X v x=1 := by
  unfold projection
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h (j x : ZMod p) : -x*j=(-j)*x := by ring
  simp only [coeff,h,←Finset.mul_sum,sum_char,neg_eq_zero,mul_ite,mul_zero,ite_smul,zero_smul]
  simp [X.zero,(Fact.out : p.Prime).ne_zero]

theorem trace_projection (hv : v ≠ 0) (x : ZMod p) :
    (projection B X v x).trace=(p:ℂ)⁻¹ * Fintype.card R := by
  simp only [projection,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,X.trace,smul_eq_zero,hv,
    or_false,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp [coeff]

private theorem star_char (a : ZMod p) : star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

theorem hermitian (x : ZMod p) : (projection B X v x).IsHermitian := by
  change (projection B X v x)ᴴ=_
  unfold projection
  rw [Matrix.conjTranspose_sum]
  have he (j : ZMod p) : (coeff x j • X.W (j • v))ᴴ = coeff x (-j) • X.W ((-j) • v) := by
    rw [Matrix.conjTranspose_smul,neg_smul,X.adjoint]
    congr 1
    change star (coeff x j)=coeff x (-j)
    simp [coeff,star_char]
  simp only [he]
  exact Equiv.sum_comp (Equiv.neg (ZMod p)) (fun j => coeff x j • X.W (j • v))





end Nonadditivity.AxisSpectrum

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Concrete finite-dimensional channels

Channels are finite rectangular Kraus families satisfying the actual matrix
completeness equation. Positivity, trace preservation, ancilla positivity,
composition, tensor products and conjugate channels are proved from that data.
No abstract channel-property hypotheses are used to establish these facts.
-/

noncomputable section

namespace Nonadditivity.Channels

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix
open Nonadditivity.Entropy

variable {ι ο κ μ ν η : Type*}



namespace KrausChannel

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]












































































end KrausChannel

section Operations

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

namespace KrausChannel

















end KrausChannel
end Operations

end Nonadditivity.Channels

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/









/-!
# Matrix utilities

Matrix helper definitions for finite-dimensional QIT. The partial trace names
follow the source notation `Tr_A` and `Tr_B`: `partialTraceA` traces out the
`A` system and leaves the `B` system, while `partialTraceB` traces out `B` and
leaves `A` [Wilde2011Qst, qit-notes.tex:7690-7706].

The partial transpose names follow the same subsystem convention on product
indices: `partialTransposeA` transposes only the `A` indices and
`partialTransposeB` transposes only the `B` indices, matching the product-basis
PPT convention [Horodecki2007Entanglement, ent-review-last.tex:2234-2290].
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section





variable {a : Type u} {b : Type v}















































































/-- Taking `Tr_B` of a Kronecker product leaves the first factor scaled by the
trace of the second factor [Wilde2011Qst, qit-notes.tex:7754-7762]. -/
theorem partialTraceB_kronecker [Fintype b] (M : CMatrix a) (N : CMatrix b) :
    partialTraceB (a := a) (b := b) (Matrix.kronecker M N) = matrixScale N.trace M := by
  ext i i'
  change (Finset.univ.sum fun j : b => M i i' * N j j) =
    (Finset.univ.sum fun j : b => N j j) * M i i'
  calc
    (Finset.univ.sum fun j : b => M i i' * N j j) =
        M i i' * (Finset.univ.sum fun j : b => N j j) := by
      simpa using (Finset.mul_sum Finset.univ (fun j : b => N j j) (M i i')).symm
    _ = (Finset.univ.sum fun j : b => N j j) * M i i' := by
      rw [mul_comm]











end

end QIT



/-! The physical Fourier ensemble for a retained Weyl subspace. -/
noncomputable section
namespace Nonadditivity.ChartRecord
open QIT Channels Entropy CoreTensor FourierRecord
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} {R M : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype M] [DecidableEq M] [Nonempty M]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt)







omit [FiniteDimensional (ZMod p) V] [Nonempty M] [Nonempty R] in
theorem retained_map (U : Submodule (ZMod p) V) (a : CMatrix (M×R)) :
    (retained B X ha U).map a = ResidualTwirl.twirl B X U a := by
  simp [retained,ResidualTwirl.twirl,displacement,KrausChannel.uniformUnitary,
    KrausChannel.randomUnitary_map,Finset.smul_sum]

















end Nonadditivity.ChartRecord

end

/-! The physical matched-window effect on a single residual coordinate is a
family of positive binary memory effects with a common operator packing bound. -/
noncomputable section
namespace Nonadditivity.AxisBlocks
open QIT Channels Entropy CoreTensor AxisSpectrum
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {p : ℕ} [Fact p.Prime] {M R V : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)





omit [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R] in
private theorem kron_sum {I : Type*} [Fintype I] (C : CMatrix M) (D : I → CMatrix R) :
    C ⊗ₖ (∑ i,D i) = ∑ i,C ⊗ₖ D i := by
  ext ⟨i,r⟩ ⟨j,s⟩ : 1
  simp [Matrix.sum_apply,Finset.mul_sum]

omit [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R] in
private theorem sub_kron (A C : CMatrix M) (D : CMatrix R) :
    (A-C) ⊗ₖ D=A ⊗ₖ D-C ⊗ₖ D := by
  ext ⟨i,r⟩ ⟨j,s⟩ : 1
  simp [sub_mul]



omit [DecidableEq R] [Nonempty R] in
private theorem nonneg_factor (C : CMatrix M) (D : CMatrix R) (t : ℝ)
    (ht : 0<t) (hD : D.trace=t) (h : 0 ≤ C ⊗ₖ D) : 0 ≤ C := by
  have hh := (QIT.partialTraceB_posSemidef (Matrix.nonneg_iff_posSemidef.mp h)).nonneg
  change 0 ≤ QIT.partialTraceB (C ⊗ₖ D) at hh
  rw [show QIT.partialTraceB (C ⊗ₖ D)=D.trace • C from QIT.partialTraceB_kronecker C D,hD] at hh
  have hl := smul_nonneg (α:=ℝ) (inv_nonneg.mpr ht.le) (show 0 ≤ t • C from hh)
  simpa [smul_smul,ht.ne'] using hl

omit [Fintype V] [FiniteDimensional (ZMod p) V] in
include ha in
private theorem positive_blocks (hv : v≠0) (E : ZMod p → CMatrix M)
    (h : 0 ≤ ∑ x,E x ⊗ₖ projection B X v x) (y : ZMod p) : 0 ≤ E y := by
  let D := projection B X v
  let A : CMatrix (M×R) := (1:CMatrix M) ⊗ₖ D y
  have hh := ((Matrix.nonneg_iff_posSemidef.mp h).mul_mul_conjTranspose_same A).nonneg
  have term (x : ZMod p) : A * (E x ⊗ₖ D x) * Aᴴ = if x=y then E x ⊗ₖ D x else 0 := by
    dsimp only [A,D]
    rw [Matrix.conjTranspose_kronecker,(hermitian B X v y).eq,←Matrix.mul_kronecker_mul,
      ←Matrix.mul_kronecker_mul,mul_projection B X ha v]
    by_cases he : x=y <;> simp [he,Ne.symm,mul_projection B X ha v]
  have hc : A*(∑ x,E x ⊗ₖ D x)*Aᴴ=E y ⊗ₖ D y := by
    simp only [Matrix.mul_sum,Matrix.sum_mul,term,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [hc] at hh
  apply nonneg_factor (E y) (D y) ((p:ℝ)⁻¹*Fintype.card R) (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)) (Nat.cast_pos.mpr Fintype.card_pos)) _ hh
  exact (trace_projection B X v hv y).trans (by push_cast; rfl)

omit [FiniteDimensional (ZMod p) V] in
include ha in
theorem effect_blocks (hv : v ≠ 0) (P : CMatrix (M×R))
    (hP : P ∈ ChartFourier.algebra B X (Submodule.span (ZMod p) {v})) (h0 : 0 ≤ P) (h1 : P ≤ 1) :
    ∃ E : ZMod p → CMatrix M, P=∑ x,E x ⊗ₖ projection B X v x ∧ ∀ x,0 ≤ E x ∧ E x ≤ 1 := by
  obtain ⟨E,hE⟩ := expand_blocks B X ha v hv P hP
  have other : 1-P=∑ x,(1-E x) ⊗ₖ projection B X v x := by
    simp only [sub_kron,Finset.sum_sub_distrib,← kron_sum,sum_projection,hE,Matrix.one_kronecker_one]
  refine ⟨E,hE,fun x => ⟨positive_blocks B X ha v hv E (hE ▸ h0) x,?_⟩⟩
  apply sub_nonneg.mp
  exact positive_blocks B X ha v hv _ (other ▸ sub_nonneg.mpr h1) x



end Nonadditivity.AxisBlocks

end

/-! A single physical cyclic-coordinate test used against every enlarged mask. -/

open Nonadditivity
open QIT Channels Entropy FourierRecord CoreTensor ChartRecord
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {M R V : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Nonempty M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt)
    (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (hd : Fintype.card V=Fintype.card R*Fintype.card R)
include ha hn h₂ hd

theorem solution (a : DensityMatrix (M×R)) (v : V) (hv : v ≠ 0)
    (P : CMatrix (M×R)) (h0 : 0 ≤ P) (h1 : P ≤ 1) (k : ℝ) (hk : 0 < k)
    (hfix : (retained B X ha (Submodule.span (ZMod p) {v})).map P=P)
    (hpack : (full B X ha).map P ≤ k • 1) :
    let line := Submodule.span (ZMod p) {v}
    let old := (retained B X ha line).output a
    ∃ A : ZMod p → CMatrix (M×M),
      (∀ s,0 ≤ A s ∧ A s ≤ 1) ∧ (∑ s,A s) ≤ ((p:ℝ)*k) • 1 ∧
      ∀ (U : Submodule (ZMod p) V), v∉U →
      let b := (retained B X ha U).output a
      let α := (retained B X ha (U⊔line)).output a
      ((α.matrix*P).trace=(old.matrix*P).trace) ∧
      ∀ (C : U → CMatrix M),
      (∑ u,C u ⊗ₖ X.W u.val)=((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b →
      k*(∑ w,mass (Flagged.bellAmplitude (C w))*((ket (Flagged.bellAmplitude (C w))).matrix*
        A (B v w.val)).trace.re)=(P*CFC.sqrt b.matrix*P*CFC.sqrt b.matrix).trace.re := by
  let line := Submodule.span (ZMod p) {v}
  have hmem : P ∈ ChartFourier.algebra B X line := by
    rw [←hfix,retained_map]
    exact ResidualTwirl.twirl_mem B X line ha hn h₂ hd _
  obtain ⟨E,hE,he⟩ := AxisBlocks.effect_blocks B X ha v hv P hmem h0 h1
  let H := (p:ℝ)*k
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hH : 0<H := mul_pos hp hk
  have ee := AxisBlocks.packing B X ha v hv hn h₂ hd P E k hE hpack
  have tests := ShiftTests.shift_test_packing E H hH (fun x => (he x).1) (fun x => (he x).2) ee
  refine ⟨fun s => H⁻¹ • ShiftTests.shiftTest E s,tests.1,tests.2,?_⟩
  intro U hU
  have h₁ := retained_expectation B X ha line (U⊔line) le_sup_right h₂ a.matrix P hmem
  have h₀ := retained_expectation B X ha line line le_rfl h₂ a.matrix P hmem
  refine ⟨h₁.trans h₀.symm,?_⟩
  intro C hC
  have h := AxisReadout.normalized B X ha U v h₂ hU _ C E hC
    (fun x => (Matrix.nonneg_iff_posSemidef.mp (he x).1).isHermitian) P hE H hH
  dsimp only [H] at h
  exact (mul_left_cancel₀ hp.ne') ((mul_assoc _ _ _).symm.trans h)
