-- Prove2me | solution 1 for QIT.State.sandwichedRenyiRotatedKraus_tracePairingBound_of_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:48:38.417949+00:00
-- url     : https://prove2.me/submissions/0c6d5897-f397-4de1-893e-f0a8ec225342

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
import Theorems.hex_30.hex_da.Thm_QIT_MatrixMap_abs_trace_mul_le_of_traceNorm_le_one_of_scaled_contraction
import Theorems.hex_62.hex_2e.Thm_QIT_MatrixMap_cMatrix_conjTranspose_mul_self_le_one_of_l2OperatorNorm_le_one
import Theorems.hex_40.hex_36.Thm_QIT_MatrixMap_traceNorm_cMatrixPosDefComplexPower_eq_psdTracePower_re
import Theorems.hex_b2.hex_3f.Thm_QIT_State_sandwichedRenyiBeigiNormalizedInputPath_traceNorm_le_of_re_eq_zero
import Theorems.hex_e5.hex_66.Thm_QIT_State_sandwichedRenyiWeightedMapComplex_normalizedBeigi_scaled_opNorm_le_of_re_eq_neg_half
import Theorems.hex_b3.hex_9b.Thm_QIT_State_sandwichedRenyiWeightedTraceFamily_normalizedBeigi_bddAbove_closedStrip
import Theorems.hex_8f.hex_2b.Thm_QIT_State_sandwichedRenyiWeightedTraceFamily_normalizedBeigi_left_bound
import Theorems.hex_f2.hex_47.Thm_QIT_State_sandwichedRenyi_tracePairingBound_of_normalizedBeigiPaths
import Theorems.hex_d4.hex_85.Thm_QIT_psdTracePower_pos_of_ne_zero
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# Finite-dimensional states

Density states are positive semidefinite complex matrices with trace one.
Product states are represented by Kronecker products, matching tensor-product
state notation in the source material [Tomamichel2015FiniteResources,
prelim.tex:38-43], product-state usage in [Wilde2011Qst,
qit-notes.tex:7294-7299], and IID factorization in [Wilde2011Qst,
qit-notes.tex:1888-1920].
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section



namespace State

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]



/-- A normalized finite-dimensional state has a nonempty index type. -/
theorem nonempty (rho : State a) : Nonempty a := by
  classical
  by_contra h
  haveI : IsEmpty a := not_nonempty_iff.mp h
  have htrace := rho.trace_eq_one
  simp [Matrix.trace] at htrace































/-! The identity tensor matrix is a state-level building block used by
conditional entropy definitions. -/



















variable [Fintype c] [DecidableEq c]

































end State

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/














/-!
# Finite-dimensional Schatten `p`-norm kernels

This module introduces the PSD matrix power-trace expression, the associated
spectral Schatten `p`-norm expression, and the finite-dimensional PSD trace
Holder upper bounds used by the one-shot Renyi proof route.

The reverse-Holder and support-domination side of the route is handled by
separate negative-power infrastructure.
-/

section

open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]























namespace Matrix

























variable {r : Type v} [Fintype r] [DecidableEq r]











end Matrix








































































namespace State

variable {b : Type v} [Fintype b] [DecidableEq b]





end State





















section RpowContinuity

open scoped Matrix.Norms.L2Operator



























end RpowContinuity








































































































namespace SchattenOrder



















end SchattenOrder















/-- A nonzero PSD matrix has strictly positive spectral Schatten `p`-norm
expression. -/
theorem psdSchattenPNorm_pos_of_ne_zero
    (A : CMatrix a) (hA : A.PosSemidef) {p : SchattenOrder}
    (hAne : A ≠ 0) :
    0 < psdSchattenPNorm A hA p :=
  Real.rpow_pos_of_pos (psdTracePower_pos_of_ne_zero A hA hAne) (1 / (p : ℝ))









/-- A positive-definite matrix has strictly positive spectral Schatten
`p`-norm expression on any nonempty finite space. -/
theorem psdSchattenPNorm_pos_of_posDef [Nonempty a]
    {A : CMatrix a} (hA : A.PosDef) {p : SchattenOrder} :
    0 < psdSchattenPNorm A hA.posSemidef p := by
  have hAne : A ≠ 0 := by
    intro hzero
    have htr : (0 : ℂ) < A.trace := Matrix.PosDef.trace_pos hA
    rw [hzero] at htr
    simp at htr
  exact psdSchattenPNorm_pos_of_ne_zero A hA.posSemidef hAne

















































































































end

end QIT

end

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

section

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







































































































/-- On the `p = ∞` boundary of the local Beigi strip, the dual path's trace
norm is exactly its `q`-power trace. -/
theorem sandwichedRenyiBeigiDualPath_traceNorm_of_re_eq_neg_half
    {B : CMatrix b} (hB : B.PosDef) (q : ℝ) {z : ℂ}
    (hz : z.re = -(1 / 2 : ℝ)) :
    traceNorm (sandwichedRenyiBeigiDualPath B hB q z) =
      psdTracePower B hB.posSemidef q := by
  have hexp_re : (-(2 * (q : ℂ) * z)).re = q := by
    simp [hz]
    ring
  simpa [sandwichedRenyiBeigiDualPath, hexp_re] using
    MatrixMap.traceNorm_cMatrixPosDefComplexPower_eq_psdTracePower_re hB
      (-(2 * (q : ℂ) * z))

/-- A `q`-unit-ball dual witness gives trace-norm control of the Beigi dual
path on the `p = ∞` boundary. -/
theorem sandwichedRenyiBeigiDualPath_traceNorm_le_one_of_re_eq_neg_half
    {B : CMatrix b} (hB : B.PosDef) {q : ℝ}
    (hBq : psdTracePower B hB.posSemidef q ≤ 1)
    {z : ℂ} (hz : z.re = -(1 / 2 : ℝ)) :
    traceNorm (sandwichedRenyiBeigiDualPath B hB q z) ≤ 1 := by
  rw [sandwichedRenyiBeigiDualPath_traceNorm_of_re_eq_neg_half hB q hz]
  exact hBq











section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness



/-- Fully discharged left-boundary estimate for the normalized Beigi paths.

This is the `p = 1` endpoint in the α > 1 Beigi interpolation spine, up to the
standard positivity of the normalizing Schatten value. -/
theorem sandwichedRenyiWeightedTraceFamily_normalizedBeigi_left_bound_of_pos
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (A : CMatrix a) (hA : A.PosDef)
    (B : CMatrix b) (hB : B.PosDef)
    {α q : ℝ} (hα : 0 < α)
    (hCpos : 0 < psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩) :
    ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
          (sandwichedRenyiBeigiNormalizedInputPath A hA α
            (psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩))
          (sandwichedRenyiBeigiDualPath B hB q) z‖ ≤
        psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩ := by
  exact sandwichedRenyiWeightedTraceFamily_normalizedBeigi_left_bound
    σ hσ τ hτ K hTP A hA B hB α q
    (psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩)
    (fun z hz =>
      sandwichedRenyiBeigiNormalizedInputPath_traceNorm_le_of_re_eq_zero
        hA hα rfl hCpos hz)

/-- Right-boundary trace-family estimate from the weighted output
operator-contraction condition.

This isolates the remaining `p = ∞` Beigi endpoint: once the weighted output
matrix is in the operator unit ball after scaling by `C`, the dual path's
trace-norm unit-ball condition gives the scalar trace-family bound. -/
theorem sandwichedRenyiWeightedTraceFamily_right_bound_of_scaled_contraction
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (Apath : ℂ → CMatrix a) (Bpath : ℂ → CMatrix b)
    {C : ℝ} (hCpos : 0 < C) :
    (∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      Matrix.conjTranspose (((C : ℂ)⁻¹) •
          sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z (Apath z)) *
        (((C : ℂ)⁻¹) •
          sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z (Apath z)) ≤ 1) →
    (∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      traceNorm (Bpath z) ≤ 1) →
    ∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath z‖ ≤ C := by
  intro hW hB z hz
  let W : CMatrix b := sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z (Apath z)
  let Y : CMatrix b := Bpath z
  have hpair :=
    MatrixMap.abs_trace_mul_le_of_traceNorm_le_one_of_scaled_contraction
      Y W hCpos (by simpa [Y] using hB z hz) (by simpa [W] using hW z hz)
  simpa [sandwichedRenyiWeightedTraceFamily, W, Y, Complex.abs] using hpair

/-- Concrete normalized Beigi right-boundary handoff.

The theorem discharges the dual-path trace-norm endpoint from the `q`-unit-ball
hypothesis and leaves only the source-critical weighted-map operator
contraction as an assumption. -/
theorem sandwichedRenyiWeightedTraceFamily_normalizedBeigi_right_bound_of_scaled_contraction
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (A : CMatrix a) (hA : A.PosDef)
    (B : CMatrix b) (hB : B.PosDef)
    {α q : ℝ} (hα : 0 < α)
    (hCpos : 0 < psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩)
    (hBq : psdTracePower B hB.posSemidef q ≤ 1)
    (hW : ∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      Matrix.conjTranspose (((psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩ : ℂ)⁻¹) •
          sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
            (sandwichedRenyiBeigiNormalizedInputPath A hA α
              (psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩) z)) *
        (((psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩ : ℂ)⁻¹) •
          sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
            (sandwichedRenyiBeigiNormalizedInputPath A hA α
              (psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩) z)) ≤ 1) :
    ∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
      ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
          (sandwichedRenyiBeigiNormalizedInputPath A hA α
            (psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩))
          (sandwichedRenyiBeigiDualPath B hB q) z‖ ≤
        psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩ := by
  exact sandwichedRenyiWeightedTraceFamily_right_bound_of_scaled_contraction
    σ hσ τ hτ K
    (sandwichedRenyiBeigiNormalizedInputPath A hA α
      (psdSchattenPNorm A hA.posSemidef ⟨α, hα⟩))
    (sandwichedRenyiBeigiDualPath B hB q)
    hCpos hW
    (fun z hz =>
      sandwichedRenyiBeigiDualPath_traceNorm_le_one_of_re_eq_neg_half
        hB hBq (by simpa using hz))

















/-- Beigi `p = ∞` endpoint in the matrix unit-ball form used by the local
trace-norm variational handoff. -/
theorem sandwichedRenyiWeightedMapComplex_normalizedBeigi_scaled_contraction_of_re_eq_neg_half
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hτK : MatrixMap.ofKraus K σ.matrix = τ.matrix)
    {A : CMatrix a} (hA : A.PosDef) (α C : ℝ) (hCpos : 0 < C)
    {z : ℂ} (hz : z.re = -(1 / 2 : ℝ)) :
    Matrix.conjTranspose (((C : ℂ)⁻¹) •
        sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
          (sandwichedRenyiBeigiNormalizedInputPath A hA α C z)) *
      (((C : ℂ)⁻¹) •
        sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
          (sandwichedRenyiBeigiNormalizedInputPath A hA α C z)) ≤ 1 := by
  exact MatrixMap.cMatrix_conjTranspose_mul_self_le_one_of_l2OperatorNorm_le_one _
    (sandwichedRenyiWeightedMapComplex_normalizedBeigi_scaled_opNorm_le_of_re_eq_neg_half
      σ hσ τ hτ K hτK hA α C hCpos hz)









/-- Normalized Beigi trace-pairing bound from the two endpoint estimates, with
the `p = ∞` endpoint isolated as the weighted-map scaled-contraction theorem.

This is the source-aligned bridge immediately before the final
Riesz-Thorin/Beigi contraction step: it discharges analyticity and the complete
`p = 1` boundary, and it discharges the dual-path part of the `p = ∞`
boundary from the `q`-unit-ball hypothesis. -/
theorem sandwichedRenyi_tracePairingBound_of_normalizedBeigi_weightedEndpoint
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosDef) {B : CMatrix b} (hB : B.PosDef)
    (hCpos : 0 < psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩)
    (hBq : psdTracePower B hB.posSemidef q ≤ 1)
    (hBounded : BddAbove
      ((norm ∘
        (fun w : ℂ =>
          sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
            (sandwichedRenyiBeigiNormalizedInputPath A hA α
              (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))
            (sandwichedRenyiBeigiDualPath B hB q) (-(w / 2)))) ''
        Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (hWeightedEndpoint :
      ∀ z ∈ Complex.re ⁻¹' ({-(1 / 2 : ℝ)} : Set ℝ),
        Matrix.conjTranspose (((psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ : ℂ)⁻¹) •
            sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
              (sandwichedRenyiBeigiNormalizedInputPath A hA α
                (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩) z)) *
          (((psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ : ℂ)⁻¹) •
            sandwichedRenyiWeightedMapComplex σ hσ τ hτ K z
              (sandwichedRenyiBeigiNormalizedInputPath A hA α
                (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩) z)) ≤ 1) :
    (((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace).re ≤
      psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ := by
  exact sandwichedRenyi_tracePairingBound_of_normalizedBeigiPaths
    σ hσ τ hτ K α q hpq hA hB hCpos hBounded
    (sandwichedRenyiWeightedTraceFamily_normalizedBeigi_left_bound_of_pos
      σ hσ τ hτ K hTP A hA B hB hpq.pos hCpos)
    (sandwichedRenyiWeightedTraceFamily_normalizedBeigi_right_bound_of_scaled_contraction
      σ hσ τ hτ K A hA B hB hpq.pos hCpos hBq hWeightedEndpoint)

/-- Normalized Beigi trace-pairing bound with the `p = ∞` weighted endpoint
fully discharged.

The only remaining analytic side condition is the standard closed-strip
boundedness hypothesis required by the local Hadamard three-lines theorem. -/
theorem sandwichedRenyi_tracePairingBound_of_normalizedBeigi
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (hτK : MatrixMap.ofKraus K σ.matrix = τ.matrix)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosDef) {B : CMatrix b} (hB : B.PosDef)
    (hCpos : 0 < psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩)
    (hBq : psdTracePower B hB.posSemidef q ≤ 1)
    (hBounded : BddAbove
      ((norm ∘
        (fun w : ℂ =>
          sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
            (sandwichedRenyiBeigiNormalizedInputPath A hA α
              (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))
            (sandwichedRenyiBeigiDualPath B hB q) (-(w / 2)))) ''
        Complex.HadamardThreeLines.verticalClosedStrip 0 1)) :
    (((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace).re ≤
      psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ := by
  exact sandwichedRenyi_tracePairingBound_of_normalizedBeigi_weightedEndpoint
    σ hσ τ hτ K hTP α q hpq hA hB hCpos hBq hBounded
    (fun z hz =>
      sandwichedRenyiWeightedMapComplex_normalizedBeigi_scaled_contraction_of_re_eq_neg_half
        σ hσ τ hτ K hτK hA α
        (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩) hCpos
        (by simpa using hz))

/-- Normalized Beigi trace-pairing bound with all endpoint and closed-strip
analytic side conditions discharged.

This is the source-faithful α > 1 interpolation trace-pairing theorem in the
current full-rank/PosDef domain. It no longer assumes the target DPI, the
rotated-adjoint `q`-ball contraction, or an external boundedness hypothesis. -/
theorem sandwichedRenyi_tracePairingBound_of_normalizedBeigi_closedStrip
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (hτK : MatrixMap.ofKraus K σ.matrix = τ.matrix)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosDef) {B : CMatrix b} (hB : B.PosDef)
    (hCpos : 0 < psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩)
    (hBq : psdTracePower B hB.posSemidef q ≤ 1) :
    (((MatrixMap.ofKraus (sandwichedRenyiRotatedKraus σ τ K α) A) * B).trace).re ≤
      psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ := by
  exact sandwichedRenyi_tracePairingBound_of_normalizedBeigi
    σ hσ τ hτ K hTP hτK α q hpq hA hB hCpos hBq
    (sandwichedRenyiWeightedTraceFamily_normalizedBeigi_bddAbove_closedStrip
      σ hσ τ hτ K A hA B hB α q (psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩))





































































































































end State

end

end QIT

end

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
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (σ : State a) (Φ : Channel a b) (hK : Φ.map = MatrixMap.ofKraus K)
    (hσ : σ.matrix.PosDef) (hσΦ : (Φ.applyState σ).matrix.PosDef)
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosDef) {B : CMatrix b} (hB : B.PosDef)
    (hBq : psdTracePower B hB.posSemidef q ≤ 1) :
    (((MatrixMap.ofKraus
        (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) A) *
        B).trace).re ≤
      psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ := by
  haveI : Nonempty a := σ.nonempty
  have hCpos : 0 < psdSchattenPNorm A hA.posSemidef ⟨α, hpq.pos⟩ :=
    psdSchattenPNorm_pos_of_posDef hA
  have hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K) := by
    rw [← hK]
    exact Φ.tracePreserving
  have hτK : MatrixMap.ofKraus K σ.matrix = (Φ.applyState σ).matrix := by
    rw [← hK]
    rfl
  exact sandwichedRenyi_tracePairingBound_of_normalizedBeigi_closedStrip
    σ hσ (Φ.applyState σ) hσΦ K hTP hτK α q hpq
    hA hB hCpos hBq
