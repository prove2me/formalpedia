-- Prove2me | solution 1 for Nonadditivity.PhysicalRecord.bounds
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:49.330745+00:00
-- url     : https://prove2.me/submissions/201fa227-690b-4282-8b05-6d7e5da39a7f

import Definitions.hex_12.hex_51.Def_CapacityGap_PhysicalRecord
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
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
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
import Theorems.hex_5a.hex_d8.Thm_Nonadditivity_ChartFourier_characters
import Theorems.hex_cb.hex_8a.Thm_Nonadditivity_ChartRecord_entropy_bounds
import Theorems.hex_68.hex_19.Thm_Nonadditivity_ChartRecord_full_map
import Theorems.hex_a3.hex_27.Thm_Nonadditivity_ChartRecord_full_retained
import Theorems.hex_ac.hex_94.Thm_Nonadditivity_CoreMaskTwirl_physical_chart
import Theorems.hex_8b.hex_b4.Thm_Nonadditivity_CoreTensor_residual_nondegenerate

/-! Trace orthogonality and spanning of the physical Weyl matrices. -/
noncomputable section
namespace Nonadditivity.WeylBasis
open Finset
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {V d : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d]

variable (B : LinearMap.BilinForm (ZMod p) V) (W : V → Matrix d d ℂ)
    (ha : B.IsAlt)
    (hm : ∀ v w, W v * W w = ZMod.stdAddChar (B v w / 2) • W (v+w))
    (hadj : ∀ v, W (-v)=(W v)ᴴ)
    (htr : ∀ v, (W v).trace = if v=0 then (Fintype.card d : ℂ) else 0)





include ha hm hadj htr in
/-- Orthogonality proves independence, with no rank assumption beyond a nonempty register. -/
theorem independent : LinearIndependent ℂ W := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc v
  have h := congrArg (fun M : Matrix d d ℂ => ((W v)ᴴ * M).trace) hc
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
    smul_eq_mul,orthogonal B W ha hm hadj htr,Matrix.trace_zero,mul_ite,mul_zero] at h
  simpa using h



end Nonadditivity.WeylBasis

end

/-! Fourier expansion and the conjugation characters in the physical residual chart. -/
noncomputable section
namespace Nonadditivity.ChartFourier
open Finset
open scoped Classical Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]

variable (B : LinearMap.BilinForm (ZMod p) V) (X : CoreTensor.Representation B R)
    (U : Submodule (ZMod p) V)

















omit [Fintype V] in
theorem component_character (ha : B.IsAlt) (h₂ : (2:ZMod p)≠0)
    (y w : V) (C : Matrix M M ℂ) :
    ((1:Matrix M M ℂ) ⊗ₖ X.W y) * (C ⊗ₖ X.W w) * ((1:Matrix M M ℂ) ⊗ₖ X.W y)ᴴ =
      ZMod.stdAddChar (B y w) • (C ⊗ₖ X.W w) := by
  rw [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,
    conjugate B X ha h₂,Matrix.kronecker_smul]
  simp



end Nonadditivity.ChartFourier

end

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
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/




/-!
# Ensembles of actual quantum states

Every average below is proved positive semidefinite and trace one. The
Holevo quantity is a supremum over normalized finite ensembles of states in
the specified output set. Entropies use natural logarithms.
-/

noncomputable section

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]





























end Nonadditivity.Entropy

namespace Nonadditivity.StateEnsembles

open Entropy
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

































end Nonadditivity.StateEnsembles

end

/-! Full residual Weyl averaging projects a matrix onto the supported Fourier algebra. -/
noncomputable section
namespace Nonadditivity.ResidualTwirl
open Finset CoreTensor ChartFourier
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R)
    (U : Submodule (ZMod p) V)



omit [FiniteDimensional (ZMod p) V] [Fintype M] [DecidableEq M] in
/-- Coefficients in the full residual Weyl basis can be extracted independently
for every memory pair of indices. -/
theorem expand_full (ha : B.IsAlt) (hd : Fintype.card V=Fintype.card R*Fintype.card R)
    (b : Matrix (M×R) (M×R) ℂ) :
    ∃ C : V → Matrix M M ℂ, b = ∑ w, C w ⊗ₖ X.W w := by
  classical
  let f := basisOfLinearIndependentOfCardEqFinrank (WeylBasis.independent B X.W ha X.mul X.adjoint X.trace)
    (by simpa [Module.finrank_matrix] using hd)
  have hf : (f : V → Matrix R R ℂ)=X.W := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let slice (i j : M) : Matrix R R ℂ := fun r s => b (i,r) (j,s)
  let C (w : V) : Matrix M M ℂ := fun i j => (f.repr (slice i j)) w
  refine ⟨C,Matrix.ext ?_⟩
  rintro ⟨i,r⟩ ⟨j,s⟩
  have h := congrFun (congrFun (f.sum_repr (slice i j)) r) s
  simpa only [hf,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,C,slice] using h.symm

omit [DecidableEq V] in
private theorem sum_character (ha : B.IsAlt) (hn : B.Nondegenerate) (w : V) :
    ∑ y : B.orthogonal U, ZMod.stdAddChar (B y.val w) =
      if w∈U then (Fintype.card (B.orthogonal U):ℂ) else 0 := by
  by_cases h : w ∈ U
  · have zero (y : B.orthogonal U) : B y.val w=0 := ha.isRefl _ _ (y.property _ h)
    simp [zero,h]
  · rw [if_neg h]
    let ψ := ZMod.stdAddChar.compAddMonoidHom ((B.flip w).comp (B.orthogonal U).subtype).toAddMonoidHom
    change ∑ y, ψ y=0
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro hz
    apply h
    rw [←LinearMap.BilinForm.orthogonal_orthogonal hn ha.isRefl U]
    intro y hy
    change B y w=0
    apply ZMod.injective_stdAddChar
    change ψ ⟨y,hy⟩=_
    simp [hz]

omit [Nonempty R] in
/-- Averaging the conjugations removes exactly the displacement components
outside U. The statement applies to arbitrary memory operators. -/
theorem twirl_component (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (w : V) (C : Matrix M M ℂ) :
    twirl B X U (C ⊗ₖ X.W w) = if w∈U then C ⊗ₖ X.W w else 0 := by
  unfold twirl
  simp_rw [component_character B X ha h₂]
  rw [←Finset.sum_smul,sum_character B U ha hn w]
  split_ifs
  · exact inv_smul_smul₀ (show (Fintype.card (B.orthogonal U):ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero) _
  · simp







end Nonadditivity.ResidualTwirl

end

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

omit [FiniteDimensional (ZMod p) V] [Nonempty M] [Nonempty R] in
theorem full_atom (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (w : V) (C : CMatrix M) :
    (full B X ha).map (C ⊗ₖ X.W w) = if w=0 then C ⊗ₖ X.W w else 0 := by
  have H := ChartFourier.characters B hn w 0
  simp only [map_zero,AddChar.map_zero_eq_one,star_one,mul_one] at H
  simp only [full,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,displacement,
    ChartFourier.component_character B X ha h₂,smul_smul,←Finset.sum_smul,←Finset.mul_sum,H]
  split <;> simp [Fintype.card_ne_zero]

omit [Nonempty M] [Nonempty R] in
theorem map_sum {I J : Type*} [Fintype I] [Fintype J] (T : KrausChannel (M×R) (M×R) J)
      (Z : I → CMatrix (M×R)) : T.map (∑ i,Z i)=∑ i,T.map (Z i) := by
  simp only [KrausChannel.map,Matrix.mul_sum,Matrix.sum_mul]
  rw [Finset.sum_comm]





omit [Nonempty M] [FiniteDimensional (ZMod p) V] in
theorem full_tensor (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (a : DensityMatrix (M×R)) :
    (full B X ha).output a = (memory a).tensor (maximallyMixed R) :=
  DensityMatrix.ext (full_map B X ha hn h₂ hd a.matrix)

omit [Nonempty M] in
theorem memory_entropy (U : Submodule (ZMod p) V) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (a : DensityMatrix (M×R)) :
    (memory ((retained B X ha U).output a)).vonNeumann =
      ((full B X ha).output a).vonNeumann - Real.log (Fintype.card R) := by
  rw [←full_retained B X ha U hn h₂ hd a,full_tensor B X ha hn h₂ hd,DensityMatrix.tensor_entropy,
    maximallyMixed_entropy]
  abel





end Nonadditivity.ChartRecord

end

/-! Positivity, normalization and entropy under a physical matrix chart. -/
noncomputable section
namespace Nonadditivity.ChartTransport
open Entropy
open scoped Matrix Classical MatrixOrder Matrix.Norms.L2Operator ComplexOrder
variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
variable (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix e e ℂ)











theorem map_cfc (f : ℝ → ℝ) (a : Matrix d d ℂ) (ha : a.IsHermitian) :
    g (cfc f a) = cfc f (g a) := by
  refine StarAlgHomClass.map_cfc (S:=ℂ) g f a ?_ ?_ ?_ ?_
  · rw [ha.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  · exact g.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  · exact ha.isSelfAdjoint
  · exact ha.isSelfAdjoint.map g

private theorem entropy_trace (a : DensityMatrix d) :
    a.vonNeumann = -(cfc (fun x : ℝ => x*Real.log x) a.matrix).trace.re := by
  rw [Matrix.IsHermitian.cfc_eq (𝕜:=ℂ) a.positive.isHermitian]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,Matrix.trace_diagonal]
  simp [DensityMatrix.vonNeumann,shannon,DensityMatrix.weights]

/-- All entropies use the original density-matrix normalization and natural logarithm. -/
theorem entropy (a : DensityMatrix d) : (state g a).vonNeumann = a.vonNeumann := by
  rw [entropy_trace,entropy_trace]
  change -(cfc _ (g a.matrix)).trace.re=_
  rw [←map_cfc g _ _ a.positive.isHermitian,trace]

end Nonadditivity.ChartTransport

end

/-! For the original physical mask channels, the same ensemble obeys both entropy bounds. -/
noncomputable section
namespace Nonadditivity.PhysicalRecord
open Finset Channels Entropy CoreTensor FourierRecord
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]

theorem retained_bot_map (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R)
    (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (hd : Fintype.card V=Fintype.card R*Fintype.card R)
    (a : Matrix (M×R) (M×R) ℂ) :
    (ChartRecord.retained B X ha ⊥).map a = (ChartRecord.full B X ha).map a := by
  obtain ⟨C,hC⟩ := ResidualTwirl.expand_full B X ha hd a
  rw [hC,ChartRecord.map_sum,ChartRecord.map_sum]
  apply sum_congr rfl
  intro w _
  rw [ChartRecord.retained_map,ResidualTwirl.twirl_component B X ⊥ ha hn h₂,ChartRecord.full_atom B X ha hn h₂]
  simp only [Submodule.mem_bot]

theorem retained_bot (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R)
    (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (hd : Fintype.card V=Fintype.card R*Fintype.card R)
    (a : DensityMatrix (M×R)) :
    (ChartRecord.retained B X ha ⊥).output a = (ChartRecord.full B X ha).output a :=
  DensityMatrix.ext (retained_bot_map B X ha hn h₂ hd a.matrix)

variable {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (h₂ : (2:ZMod p)≠0) (X : Representation B d) (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d)





end Nonadditivity.PhysicalRecord

end

/-! For the original physical mask channels, the same ensemble obeys both entropy bounds. -/

open Nonadditivity
open Nonadditivity.PhysicalRecord
open Finset Channels Entropy CoreTensor FourierRecord
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]





variable {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (h₂ : (2:ZMod p)≠0) (X : Representation B d) (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d)
include h₂ hd

theorem solution (core : Fin m → Bool) (S : Submodule (ZMod p) (Fin m → ZMod p)) (hS : DualMask.retained core=S)
    (hcore : CoreCompletion.radical B S=⊥) :
    ∃ (r : Submodule (ZMod p) S) (s : Submodule (ZMod p) (B.orthogonal S))
      (C : Representation (B.restrict (B.orthogonal S)) s)
      (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix (r×s) (r×s) ℂ),
      Fintype.card S=Fintype.card r*Fintype.card r ∧
      Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s ∧
      (∀ (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S)),
        DualMask.retained mask=CoreMaskTwirl.total B S U → ∀ b : Matrix d d ℂ,
          g ((MaskAction.conditionalChannel mask (DualMask.displacement B ha hn X)).map b) =
            ResidualTwirl.twirl (B.restrict (B.orthogonal S)) C U (g b)) ∧
      ∀ (a : DensityMatrix d) (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S)),
        DualMask.retained mask = CoreMaskTwirl.total B S U →
        ∃ D : U → Matrix r r ℂ,
          (∑ u, D u ⊗ₖ C.W u.val) = ((Real.sqrt (Fintype.card s):ℝ):ℂ) •
            Affinity.root (ChartTransport.state g (masked B ha hn X mask a)) ∧
          ∃ hD : ∑ u, mass (Flagged.bellAmplitude (D u))=1,
            (masked B ha hn X core a).vonNeumann-(masked B ha hn X mask a).vonNeumann ≤
              shannon (fun u => mass (Flagged.bellAmplitude (D u))) ∧
            (vectorEnsemble (fun u => Flagged.bellAmplitude (D u)) hD).holevoInformation*Real.log 2 ≤
              2*((masked B ha hn X core a).vonNeumann-Real.log (Fintype.card s)) := by
  obtain ⟨r,s,hc,A,C,g,cr,cs,hg,ht⟩ := CoreMaskTwirl.physical_chart B ha hn h₂ S hcore X hd
  let D := B.restrict (B.orthogonal S)
  have hD : D.IsAlt := fun x => ha x.val
  have hN := (residual_nondegenerate B ha hn S hcore).2.2
  have ht' (a : DensityMatrix d) (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S))
      (h : DualMask.retained mask=CoreMaskTwirl.total B S U) :
      ChartTransport.state g (masked B ha hn X mask a) = (ChartRecord.retained D C hD U).output (ChartTransport.state g a) := by
    apply DensityMatrix.ext
    exact (ht mask U h a.matrix).trans (ChartRecord.retained_map D C hD U _).symm
  refine ⟨r,s,C,g,cr,cs,ht,?_⟩
  intro a mask U h
  have full : ChartTransport.state g (masked B ha hn X core a) = (ChartRecord.full D C hD).output (ChartTransport.state g a) := by
    rw [←retained_bot D C hD hN h₂ cs]
    exact ht' a core ⊥ (by simpa [CoreMaskTwirl.total] using hS)
  obtain ⟨F,hF,b,hw,hm⟩ := ChartRecord.entropy_bounds D C hD U hN h₂ cs (ChartTransport.state g a)
  refine ⟨F,(ht' a mask U h).symm ▸ hF,b,?_,?_⟩
  · rwa [←ht' a mask U h,←full,ChartTransport.entropy,ChartTransport.entropy] at hw
  · rwa [ChartRecord.memory_entropy D C hD U hN h₂ cs,←full,ChartTransport.entropy] at hm
