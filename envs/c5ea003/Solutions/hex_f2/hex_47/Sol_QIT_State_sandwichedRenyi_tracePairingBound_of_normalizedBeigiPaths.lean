-- Prove2me | solution 1 for QIT.State.sandwichedRenyi_tracePairingBound_of_normalizedBeigiPaths
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:38:28.443236+00:00
-- url     : https://prove2.me/submissions/1187755c-70ff-497e-a1f1-2848a209afe0

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_06.hex_90.Thm_QIT_State_sandwichedRenyiWeightedMapComplex_ofReal_eq_ofKraus
import Theorems.hex_bc.hex_87.Thm_QIT_State_sandwichedRenyiWeightedTraceFamily_differentiable
import Theorems.hex_b0.hex_1c.Thm_QIT_State_sandwichedRenyi_tracePairingBound_of_beigiInterpolationFamily
import Theorems.hex_31.hex_d6.Thm_QIT_cMatrixPosDefComplexPower_affine_differentiable
import Theorems.hex_87.hex_c9.Thm_QIT_cMatrixPosDefComplexPower_ofReal
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# High-alpha sandwiched Renyi DPI support

Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
DPI reductions.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

namespace State

open RenyiDPI.Statement



















































/-- Real-axis specialization of the complex rotated Kraus family. -/
theorem sandwichedRenyiRotatedKrausComplex_ofReal
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ) (s : ℝ) :
    sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K (s : ℂ) =
      fun k => CFC.rpow τ.matrix s * K k * CFC.rpow σ.matrix (-s) := by
  funext k
  have hneg : -((s : ℂ)) = ((-s : ℝ) : ℂ) := by norm_num
  unfold sandwichedRenyiRotatedKrausComplex
  rw [cMatrixPosDefComplexPower_ofReal hτ s]
  rw [hneg, cMatrixPosDefComplexPower_ofReal hσ (-s)]





/-- The source-shaped real rotated Kraus family is the real-axis point of the
complex interpolation family. -/
theorem sandwichedRenyiRotatedKraus_eq_complex_ofReal
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ) (α : ℝ) :
    sandwichedRenyiRotatedKraus σ τ K α =
      sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K
        (((1 - α) / (2 * α) : ℝ) : ℂ) := by
  funext k
  rw [sandwichedRenyiRotatedKrausComplex_ofReal]
  simp [sandwichedRenyiRotatedKraus]

/-- The real interpolation point `z = -1/(2q)` of the complex rotated family is
the source-shaped rotated Kraus map for Holder-conjugate `α` and `q`. -/
theorem sandwichedRenyiRotatedKraus_eq_complex_holderTheta
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (α q : ℝ) (hpq : α.HolderConjugate q) :
    sandwichedRenyiRotatedKraus σ τ K α =
      sandwichedRenyiRotatedKrausComplex σ hσ τ hτ K (-(((1 / q : ℝ) : ℂ) / 2)) := by
  have hpoint : -((1 / q : ℝ) / 2) = (1 - α) / (2 * α) := by
    have htheta : 1 / q = 1 - 1 / α := by
      simpa [one_div] using hpq.one_sub_inv.symm
    have hα_ne : α ≠ 0 := ne_of_gt hpq.pos
    rw [htheta]
    field_simp [hα_ne]
    ring
  rw [sandwichedRenyiRotatedKraus_eq_complex_ofReal σ hσ τ hτ K α]
  congr 1
  exact_mod_cast hpoint.symm

/-- At the Holder interpolation point `z = -1/(2q)`, the analytic weighted map
is the source-shaped rotated Kraus map used in the sandwiched Renyi inner
operator. -/
theorem sandwichedRenyiWeightedMapComplex_holderTheta_eq_rotatedKraus
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (α q : ℝ) (hpq : α.HolderConjugate q) (X : CMatrix a) :
    sandwichedRenyiWeightedMapComplex σ hσ τ hτ K (-(((1 / q : ℝ) : ℂ) / 2)) X =
      MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) X := by
  have hpoint : (((-(1 / q) / 2 : ℝ) : ℂ)) = -(((1 / q : ℝ) : ℂ) / 2) := by
    norm_num [one_div, div_eq_mul_inv]
  rw [← hpoint, sandwichedRenyiWeightedMapComplex_ofReal_eq_ofKraus]
  rw [hpoint]
  rw [← sandwichedRenyiRotatedKraus_eq_complex_holderTheta σ hσ τ hτ K α q hpq]





/-- The source-faithful weighted trace family hits the rotated-Kraus trace
pairing at the Holder interpolation point when the two analytic paths hit the
chosen input and dual witness there. -/
theorem sandwichedRenyiWeightedTraceFamily_holderTheta_target
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    (Apath : ℂ → CMatrix a) (Bpath : ℂ → CMatrix b)
    (A : CMatrix a) (B : CMatrix b)
    (hAθ : Apath (-(((1 / q : ℝ) : ℂ) / 2)) = A)
    (hBθ : Bpath (-(((1 / q : ℝ) : ℂ) / 2)) = B) :
    sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath
        (-(((1 / q : ℝ) : ℂ) / 2)) =
      ((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace := by
  unfold sandwichedRenyiWeightedTraceFamily
  rw [hAθ, hBθ]
  rw [sandwichedRenyiWeightedMapComplex_holderTheta_eq_rotatedKraus
    σ hσ τ hτ K α q hpq A]



private theorem matrixPath_smul_differentiable
    {m n : Type*} [Fintype m] [Fintype n]
    {c : ℂ → ℂ} {M : ℂ → Matrix m n ℂ}
    (hc : Differentiable ℂ c) (hM : Differentiable ℂ M) :
    Differentiable ℂ fun z : ℂ => c z • M z := by
  change Differentiable ℂ fun z : ℂ => fun i j => (c z • M z) i j
  exact differentiable_pi.2 fun i =>
    differentiable_pi.2 fun j => by
      change Differentiable ℂ fun z : ℂ => c z * M z i j
      exact hc.mul (differentiable_pi.mp (differentiable_pi.mp hM i) j)







/-- The weighted trace family satisfies the `DiffContOnCl` analytic condition
required by the local Beigi three-lines handoff whenever its two matrix paths
are holomorphic. -/
theorem sandwichedRenyiWeightedTraceFamily_diffContOnCl_of_differentiable_paths
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (Apath : ℂ → CMatrix a) (Bpath : ℂ → CMatrix b)
    (hApath : Differentiable ℂ Apath) (hBpath : Differentiable ℂ Bpath) :
    DiffContOnCl ℂ
      (fun w : ℂ =>
        sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath (-(w / 2)))
      (Complex.HadamardThreeLines.verticalStrip 0 1) := by
  have hf :
      Differentiable ℂ
        (sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath) :=
    sandwichedRenyiWeightedTraceFamily_differentiable
      σ hσ τ hτ K Apath Bpath hApath hBpath
  have harg : Differentiable ℂ fun w : ℂ => -(w / 2) := by
    fun_prop
  exact (hf.comp harg).diffContOnCl

private theorem cMatrixPosDefComplexPower_one
    {A : CMatrix a} (hA : A.PosDef) :
    cMatrixPosDefComplexPower A hA (1 : ℂ) = A := by
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num]
  rw [cMatrixPosDefComplexPower_ofReal hA 1]
  exact CFC.rpow_one A (ha := Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)









theorem sandwichedRenyiBeigiDualPath_differentiable
    (B : CMatrix b) (hB : B.PosDef) (q : ℝ) :
    Differentiable ℂ (sandwichedRenyiBeigiDualPath B hB q) := by
  simpa [sandwichedRenyiBeigiDualPath] using
    cMatrixPosDefComplexPower_affine_differentiable hB ((-2 * q : ℝ) : ℂ) 0



theorem sandwichedRenyiBeigiDualPath_holderTheta
    {B : CMatrix b} (hB : B.PosDef)
    {α q : ℝ} (hpq : α.HolderConjugate q) :
    sandwichedRenyiBeigiDualPath B hB q (-(((1 / q : ℝ) : ℂ) / 2)) = B := by
  have hq_ne : q ≠ 0 := ne_of_gt hpq.symm.pos
  have hexp_real : -(2 * q * -(1 / q / 2)) = 1 := by
    field_simp [hq_ne]
  have hexp :
      (-(2 * (q : ℂ) * (-(((1 / q : ℝ) : ℂ) / 2)))) = 1 := by
    exact_mod_cast hexp_real
  rw [sandwichedRenyiBeigiDualPath, hexp]
  exact cMatrixPosDefComplexPower_one hB















theorem sandwichedRenyiBeigiNormalizedInputPath_differentiable
    (A : CMatrix a) (hA : A.PosDef) (α C : ℝ) :
    Differentiable ℂ (sandwichedRenyiBeigiNormalizedInputPath A hA α C) := by
  let e : ℂ → ℂ := fun z => (2 * (α : ℂ)) * z + (α : ℂ)
  have he : Differentiable ℂ e := by
    fun_prop
  have hscale : Differentiable ℂ fun z : ℂ =>
      Complex.exp (((1 : ℂ) - e z) * ((Real.log C : ℝ) : ℂ)) := by
    fun_prop
  have hpow : Differentiable ℂ fun z : ℂ => cMatrixPosDefComplexPower A hA (e z) := by
    simpa [e] using
      cMatrixPosDefComplexPower_affine_differentiable hA (2 * (α : ℂ)) (α : ℂ)
  simpa [sandwichedRenyiBeigiNormalizedInputPath, e] using
    matrixPath_smul_differentiable hscale hpow

theorem sandwichedRenyiBeigiNormalizedInputPath_holderTheta
    {A : CMatrix a} (hA : A.PosDef)
    {α q : ℝ} (hpq : α.HolderConjugate q) {C : ℝ} :
    sandwichedRenyiBeigiNormalizedInputPath A hA α C
        (-(((1 / q : ℝ) : ℂ) / 2)) = A := by
  have hα_ne : α ≠ 0 := ne_of_gt hpq.pos
  have hq_ne : q ≠ 0 := ne_of_gt hpq.symm.pos
  have hexp_real : 2 * α * -(1 / q / 2) + α = 1 := by
    have hsum : 1 / α + 1 / q = 1 := by
      simpa [one_div] using hpq.inv_add_inv_eq_one
    field_simp [hα_ne, hq_ne] at hsum ⊢
    nlinarith
  have hexp :
      (2 * (α : ℂ) * (-(((1 / q : ℝ) : ℂ) / 2)) + (α : ℂ)) = 1 := by
    exact_mod_cast hexp_real
  rw [sandwichedRenyiBeigiNormalizedInputPath, hexp]
  simp [cMatrixPosDefComplexPower_one hA]



section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint



/-- The normalized Beigi input path and dual path satisfy the analytic
`DiffContOnCl` condition required by the local three-lines handoff. -/
theorem sandwichedRenyiWeightedTraceFamily_diffContOnCl_normalizedBeigiPaths
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (A : CMatrix a) (hA : A.PosDef)
    (B : CMatrix b) (hB : B.PosDef)
    (α q C : ℝ) :
    DiffContOnCl ℂ
      (fun w : ℂ =>
        sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
          (sandwichedRenyiBeigiNormalizedInputPath A hA α C)
          (sandwichedRenyiBeigiDualPath B hB q) (-(w / 2)))
      (Complex.HadamardThreeLines.verticalStrip 0 1) :=
  sandwichedRenyiWeightedTraceFamily_diffContOnCl_of_differentiable_paths
    σ hσ τ hτ K
    (sandwichedRenyiBeigiNormalizedInputPath A hA α C)
    (sandwichedRenyiBeigiDualPath B hB q)
    (sandwichedRenyiBeigiNormalizedInputPath_differentiable A hA α C)
    (sandwichedRenyiBeigiDualPath_differentiable B hB q)

section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness





























/-- Source-faithful Beigi weighted-map version of the three-lines handoff.

This removes the remaining target-equality bookkeeping from the interpolation
step: once the weighted trace family has analytic control and endpoint bounds,
it yields the trace-pairing bound needed for the rotated-adjoint q-ball
contraction. -/
theorem sandwichedRenyi_tracePairingBound_of_weightedInterpolationFamily
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosSemidef) {B : CMatrix b} (hB : B.PosSemidef)
    (Apath : ℂ → CMatrix a) (Bpath : ℂ → CMatrix b)
    (hAθ : Apath (-(((1 / q : ℝ) : ℂ) / 2)) = A)
    (hBθ : Bpath (-(((1 / q : ℝ) : ℂ) / 2)) = B)
    (hCpos : 0 < psdSchattenPNorm A hA ⟨α, hpq.pos⟩)
    (hd : DiffContOnCl ℂ
      (fun w : ℂ =>
        sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath (-(w / 2)))
      (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hBounded : BddAbove
      ((norm ∘
        (fun w : ℂ =>
          sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath (-(w / 2)))) ''
        Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (hleft : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath z‖ ≤
        psdSchattenPNorm A hA ⟨α, hpq.pos⟩)
    (hright : ∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath z‖ ≤
        psdSchattenPNorm A hA ⟨α, hpq.pos⟩) :
    (((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace).re ≤
      psdSchattenPNorm A hA ⟨α, hpq.pos⟩ := by
  exact sandwichedRenyi_tracePairingBound_of_beigiInterpolationFamily
    σ hσ τ hτ K α q hpq hA hB
    (sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath)
    hCpos hd hBounded hleft hright
    (sandwichedRenyiWeightedTraceFamily_holderTheta_target
      σ hσ τ hτ K α q hpq Apath Bpath A B hAθ hBθ)















































































































































end State

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# High-alpha sandwiched Renyi DPI support

Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
DPI reductions.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

open QIT
open QIT.State

open RenyiDPI.Statement





















































































































section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness

theorem solution
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosDef) {B : CMatrix b} (hB : B.PosDef)
    (hCpos : 0 < psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩)
    (hBounded : BddAbove
      ((norm ∘
        (fun w : ℂ =>
          sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
            (sandwichedRenyiBeigiNormalizedInputPath A hA α
              (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))
            (sandwichedRenyiBeigiDualPath B hB q) (-(w / 2)))) ''
        Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (hleft : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
          (sandwichedRenyiBeigiNormalizedInputPath A hA α
            (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))
          (sandwichedRenyiBeigiDualPath B hB q) z‖ ≤
        psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩)
    (hright : ∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
          (sandwichedRenyiBeigiNormalizedInputPath A hA α
            (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))
          (sandwichedRenyiBeigiDualPath B hB q) z‖ ≤
        psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩) :
    (((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace).re ≤
      psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ := by
  exact sandwichedRenyi_tracePairingBound_of_weightedInterpolationFamily
    σ hσ τ hτ K α q hpq hA.posSemidef hB.posSemidef
    (sandwichedRenyiBeigiNormalizedInputPath A hA α
      (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))
    (sandwichedRenyiBeigiDualPath B hB q)
    (sandwichedRenyiBeigiNormalizedInputPath_holderTheta hA hpq)
    (sandwichedRenyiBeigiDualPath_holderTheta hB hpq)
    hCpos
    (sandwichedRenyiWeightedTraceFamily_diffContOnCl_normalizedBeigiPaths
      σ hσ τ hτ K A hA B hB α q (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))
    hBounded hleft hright
