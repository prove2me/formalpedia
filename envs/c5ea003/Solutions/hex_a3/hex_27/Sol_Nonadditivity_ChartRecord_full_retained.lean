-- Prove2me | solution 1 for Nonadditivity.ChartRecord.full_retained
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:13:09.379921+00:00
-- url     : https://prove2.me/submissions/ca7ce830-33a4-4cce-abe8-28facab4357d

import Definitions.hex_53.hex_50.Def_CapacityGap_ChartRecord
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
import Theorems.hex_5a.hex_d8.Thm_Nonadditivity_ChartFourier_characters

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













end Nonadditivity.ChartRecord

end

/-! The physical Fourier ensemble for a retained Weyl subspace. -/

open Nonadditivity
open Nonadditivity.ChartRecord
open QIT Channels Entropy CoreTensor FourierRecord
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} {R M : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype M] [DecidableEq M] [Nonempty M]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt)

omit [Nonempty M] in

theorem solution (U : Submodule (ZMod p) V) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (a : DensityMatrix (M×R)) :
    (full B X ha).output ((retained B X ha U).output a) = (full B X ha).output a := by
  apply DensityMatrix.ext
  change (full B X ha).map ((retained B X ha U).map a.matrix)=(full B X ha).map a.matrix
  obtain ⟨C,hC⟩ := ResidualTwirl.expand_full B X ha hd a.matrix
  rw [hC,Nonadditivity.ChartRecord.map_sum,Nonadditivity.ChartRecord.map_sum,Nonadditivity.ChartRecord.map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [retained_map,ResidualTwirl.twirl_component B X U ha hn h₂]
  split_ifs with hw
  · rfl
  · have hne : w ≠ 0 := fun h => hw (h ▸ U.zero_mem)
    rw [KrausChannel.map_zero,full_atom B X ha hn h₂,if_neg hne]
