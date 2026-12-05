-- Prove2me | solution 1 for Nonadditivity.PhysicalQueries.common
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:48.422355+00:00
-- url     : https://prove2.me/submissions/e5618390-fd0e-4b39-a531-2930d0ef2d87

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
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
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
import Mathlib.LinearAlgebra.BilinearForm.Properties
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
import Mathlib.Logic.Equiv.Fintype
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
import Theorems.hex_bc.hex_16.Thm_Nonadditivity_BlockCompletion_cardinality
import Theorems.hex_5a.hex_d8.Thm_Nonadditivity_ChartFourier_characters
import Theorems.hex_e3.hex_45.Thm_Nonadditivity_ChartQuery_supported_tests
import Theorems.hex_8b.hex_b4.Thm_Nonadditivity_CoreTensor_residual_nondegenerate
import Theorems.hex_cd.hex_dd.Thm_Nonadditivity_FourierRecord_information_nats
import Theorems.hex_30.hex_a6.Thm_Nonadditivity_PhysicalRecord_bounds

namespace Nonadditivity.AxisBlocks
end Nonadditivity.AxisBlocks

namespace Nonadditivity.AxisReadout
end Nonadditivity.AxisReadout

namespace Nonadditivity.FineWindow
end Nonadditivity.FineWindow

namespace Nonadditivity.MeanAcceptance
end Nonadditivity.MeanAcceptance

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

/-! Positivity, normalization and entropy under a physical matrix chart. -/
noncomputable section
namespace Nonadditivity.ChartTransport
open Entropy
open scoped Matrix Classical MatrixOrder Matrix.Norms.L2Operator ComplexOrder
variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
variable (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix e e ℂ)



omit [DecidableEq e] in
theorem order {a b : Matrix d d ℂ} (h : a ≤ b) : g a ≤ g b := by
  have z := positive g (Matrix.le_iff.mp h)
  rwa [map_sub,←Matrix.le_iff] at z



include g in
theorem size : Fintype.card e=Fintype.card d := by
  have h := trace g (1:Matrix d d ℂ)
  rw [map_one,Matrix.trace_one,Matrix.trace_one] at h
  exact_mod_cast h









end Nonadditivity.ChartTransport

end

/-! One fixed one-block completion rule gives bounded physical cores over every blocklength. -/
noncomputable section
namespace Nonadditivity.BlockCompletion
open Finset BlockGeometry BlockCoordinates PhysicalSprinkling
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime]



/-- The two-copy memory allowance in the physical Fourier record is exactly the completed
core rank times log p less twice its entropy deficit. -/
theorem memory {d r s : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] [Nonempty r] [Nonempty s]
    (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix (r×s) (r×s) ℂ) (b : Fin m → Bool)
    (hc : Fintype.card (DualMask.retained (p:=p) b)=Fintype.card r*Fintype.card r) (entropy : ℝ) :
    2*(entropy-Real.log (Fintype.card s)) =
      (sites b).card * Real.log (p:ℝ) - 2*(Real.log (Fintype.card d)-entropy) := by
  have cr := (cardinality (p:=p) b).symm.trans hc
  have cd := ChartTransport.size g
  rw [Fintype.card_prod] at cd
  have h : (p:ℝ)^(sites b).card = (Fintype.card r:ℝ)*Fintype.card r := by exact_mod_cast cr
  have h' := congrArg Real.log h
  have rr : (Fintype.card r:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ss : (Fintype.card s:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Real.log_pow,Real.log_mul rr rr] at h'
  rw [←cd,Nat.cast_mul,Real.log_mul rr ss]
  linarith

end Nonadditivity.BlockCompletion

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



variable {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (h₂ : (2:ZMod p)≠0) (X : Representation B d) (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d)





end Nonadditivity.PhysicalRecord

end

/-! A common Fourier-record ensemble and all of its coordinate tests on the
original physical mask states of one channel, in one completed core chart. -/
noncomputable section
namespace Nonadditivity.PhysicalQueries
open QIT Entropy Channels CoreTensor FourierRecord PhysicalRecord
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder
universe w
variable {p m : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool

omit [Nonempty d] in
private theorem transported_sqrt {e : Type*} [Fintype e] [DecidableEq e]
    (g : CMatrix d ≃⋆ₐ[ℂ] CMatrix e) (a : DensityMatrix d) :
    g (CFC.sqrt a.matrix)=CFC.sqrt (ChartTransport.state g a).matrix := by
  rw [←Affinity.root_eq_cfc a]
  have h := CFC.sqrt_mul_self (g (Affinity.root a)) (ChartTransport.positive g (Affinity.root_psd a)).nonneg
  rw [←map_mul,Affinity.root_sq] at h
  exact h.symm

omit [Nonempty d] in
private theorem transported_scalar {e : Type*} [Fintype e] [DecidableEq e]
    (g : CMatrix d ≃⋆ₐ[ℂ] CMatrix e) (k : ℝ) :
    g (k • (1:CMatrix d))=k • (1:CMatrix e) := by
  change g ((k:ℂ) • (1:CMatrix d))=(k:ℂ) • (1:CMatrix e)
  rw [map_smul,map_one]

variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (h₂ : (2:ZMod p)≠0) (X : Representation B d) (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d)



end Nonadditivity.PhysicalQueries

end

/-! A common Fourier-record ensemble and all of its coordinate tests on the
original physical mask states of one channel, in one completed core chart. -/

open Nonadditivity
open Nonadditivity.PhysicalQueries
open QIT Entropy Channels CoreTensor FourierRecord PhysicalRecord
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder
universe w
variable {p m : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool





variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (h₂ : (2:ZMod p)≠0) (X : Representation B d) (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d)
include h₂ hd

theorem solution (core : Mask) (S : Submodule (ZMod p) (Fin m → ZMod p)) (hS : DualMask.retained core=S)
    (hcore : CoreCompletion.radical B S=⊥) :
    ∃ (r : Submodule (ZMod p) S) (s : Submodule (ZMod p) (B.orthogonal S)),
      Fintype.card S=Fintype.card r*Fintype.card r ∧
      Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s ∧
      ∀ (a : DensityMatrix d) (mask : Mask) (U : Submodule (ZMod p) (B.orthogonal S)),
      DualMask.retained mask=CoreMaskTwirl.total B S U →
      ∃ (C : U → CMatrix r) (hC : ∑ w,mass (Flagged.bellAmplitude (C w))=1),
        (masked B ha hn X core a).vonNeumann-(masked B ha hn X mask a).vonNeumann ≤
          shannon (fun w => mass (Flagged.bellAmplitude (C w))) ∧
        (DensityMatrix.mixture (fun w => mass (Flagged.bellAmplitude (C w)))
          (fun _ => mass_nonneg _) hC (fun w => ket (Flagged.bellAmplitude (C w)))).vonNeumann -
          (∑ w,mass (Flagged.bellAmplitude (C w))*(ket (Flagged.bellAmplitude (C w))).vonNeumann) ≤
          (PhysicalSprinkling.sites core).card*Real.log (p:ℝ) -
            2*(Real.log (Fintype.card d)-(masked B ha hn X core a).vonNeumann) ∧
        ∀ (Q : Type w) (loc : Q → Fin m) (v : Q → B.orthogonal S), (∀ i,v i∉U) →
        ∀ (P : Q → CMatrix d) (k : ℝ), 0<k →
        (∀ i,0≤P i ∧ P i≤1) →
        (∀ i, (MaskAction.conditionalChannel core (DualMask.displacement B ha hn X)).map (P i) ≤ k • 1) →
        (∀ i, (MaskAction.conditionalChannel (Function.update core (loc i) true)
          (DualMask.displacement B ha hn X)).map (P i)=P i) →
        (∀ i,DualMask.retained (Function.update core (loc i) true)=
          CoreMaskTwirl.total B S (Submodule.span (ZMod p) {v i})) →
        (∀ i,DualMask.retained (Function.update mask (loc i) true)=
          CoreMaskTwirl.total B S (U ⊔ Submodule.span (ZMod p) {v i})) →
        ∃ A : Q → ZMod p → CMatrix (r×r),
          (∀ i y,0≤A i y ∧ A i y≤1) ∧ (∀ i,(∑ y,A i y)≤((p:ℝ)*k) • 1) ∧
          ∀ i,
          let α := masked B ha hn X (Function.update mask (loc i) true) a
          let old := masked B ha hn X (Function.update core (loc i) true) a
          let b := masked B ha hn X mask a
          (α.matrix*P i).trace=(old.matrix*P i).trace ∧
          k*(∑ w,mass (Flagged.bellAmplitude (C w))*((ket (Flagged.bellAmplitude (C w))).matrix*
            A i ((B.restrict (B.orthogonal S)) (v i) w.val)).trace.re) =
            (P i*CFC.sqrt b.matrix*P i*CFC.sqrt b.matrix).trace.re := by
  obtain ⟨r,s,Y,g,cr,cs,ht,hbounds⟩ := PhysicalRecord.bounds B ha hn h₂ X hd core S hS hcore
  let F := B.restrict (B.orthogonal S)
  have ha' : F.IsAlt := fun z => ha z.val
  have hn' := (CoreTensor.residual_nondegenerate B ha hn S hcore).2.2
  let T (mask : Mask) := MaskAction.conditionalChannel mask (DualMask.displacement B ha hn X)
  have hmap (mask : Mask) (U : Submodule (ZMod p) (B.orthogonal S))
      (h : DualMask.retained mask=CoreMaskTwirl.total B S U) (b : CMatrix d) :
      g ((T mask).map b)=(ChartRecord.retained F Y ha' U).map (g b) :=
    (ht mask U h b).trans (ChartRecord.retained_map F Y ha' U _).symm
  have hstate (mask : Mask) (U : Submodule (ZMod p) (B.orthogonal S))
      (h : DualMask.retained mask=CoreMaskTwirl.total B S U) (a : DensityMatrix d) :
      ChartTransport.state g (masked B ha hn X mask a)=(ChartRecord.retained F Y ha' U).output (ChartTransport.state g a) :=
    DensityMatrix.ext (hmap mask U h _)
  have hfull (P : CMatrix d) : g ((T core).map P)=(ChartRecord.full F Y ha').map (g P) :=
    (hmap core ⊥ (by simpa [CoreMaskTwirl.total] using hS) P).trans (PhysicalRecord.retained_bot_map F Y ha' hn' h₂ cs _)
  refine ⟨r,s,cr,cs,?_⟩
  intro a mask U hu
  obtain ⟨C,eC,hC,hgain,hmem⟩ := hbounds a mask U hu
  have cnt : Fintype.card (DualMask.retained (p:=p) core)=Fintype.card r*Fintype.card r := by rw [hS]; exact cr
  rw [information_nats,BlockCompletion.memory g core cnt] at hmem
  refine ⟨C,hC,hgain,hmem,?_⟩
  intro Q loc v fresh P k hk hP hpack hfix hline hext
  have each (i : Q) := ChartQuery.supported_tests F Y ha' hn' h₂ cs (ChartTransport.state g a)
    (v i) (fun h => fresh i (h ▸ U.zero_mem)) (g (P i))
    (by simpa only [map_zero] using ChartTransport.order g (hP i).1)
    (by simpa only [map_one] using ChartTransport.order g (hP i).2) k hk
    (by rw [←hmap _ _ (hline i),show (T (Function.update core (loc i) true)).map (P i)=P i from hfix i])
    (by rw [←hfull (P i),←transported_scalar g k]; exact ChartTransport.order g (hpack i))
  choose A hA hK hit using each
  refine ⟨A,hA,hK,?_⟩
  intro i
  have hi := hit i U (fresh i)
  dsimp only at hi
  rw [←hstate _ _ (hline i),←hstate _ _ (hext i),←hstate _ _ hu] at hi
  have acc := hi.2 C eC
  have pull (z : DensityMatrix d) : ((ChartTransport.state g z).matrix*g (P i)).trace=(z.matrix*P i).trace := by
    change (g z.matrix*g (P i)).trace=_
    rw [←map_mul,ChartTransport.trace]
  refine ⟨(pull _).symm.trans (hi.1.trans (pull _)),?_⟩
  rw [←transported_sqrt g (masked B ha hn X mask a)] at acc
  simpa only [←map_mul,ChartTransport.trace] using acc
