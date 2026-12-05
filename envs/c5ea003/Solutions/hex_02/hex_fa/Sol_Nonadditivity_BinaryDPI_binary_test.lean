-- Prove2me | solution 1 for Nonadditivity.BinaryDPI.binary_test
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:06.930765+00:00
-- url     : https://prove2.me/submissions/ae991379-d593-4ddc-b9ca-be14a2e976d1

import Definitions.hex_84.hex_95.Def_Nonadditivity_AdjointPurity
import Definitions.hex_49.hex_80.Def_CapacityGap_BinaryDPI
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
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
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
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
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
import Theorems.hex_71.hex_ba.Thm_QIT_Matrix_Supports_left_of_posSemidef_add
import Theorems.hex_bc.hex_43.Thm_QIT_State_relativeEntropyPSDReferenceE_dataProcessing_channel_ge
import Theorems.hex_c8.hex_33.Thm_QIT_State_sandwichedRenyiPSDReferenceHighAlphaCurve_tendsto_traceLogFinite_of_supports
import Theorems.hex_78.hex_b8.Thm_QIT_State_trace_mul_psdSupportLog_eq_trace_mul_cfc_logZero
import Theorems.hex_10.hex_a8.Thm_QIT_State_vonNeumann_le_log_card
import Theorems.hex_67.hex_a0.Thm_QIT_State_vonNeumann_psdSupportCompressedState_eq
import Theorems.hex_6f.hex_34.Thm_QIT_cfc_diagonal_ofReal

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

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]










theorem spectral_weights (a : DensityMatrix d) : spectral (basis a) a.weights = a.matrix :=
  a.positive.isHermitian.spectral_theorem.symm













theorem same_log (a : DensityMatrix d) :
    (a.matrix * logState a).trace.re = ∑ i, a.weights i * Real.log (a.weights i) := by
  conv_lhs => rw [← spectral_weights a]
  unfold logState spectral
  rw [← map_mul, Matrix.diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    show star (basis a : Mat d) * (basis a : Mat d) = 1 from Unitary.coe_star_mul_self _,
    Matrix.one_mul, Matrix.trace_diagonal]
  simp [← Complex.ofReal_mul]













theorem trace_mono (A : Mat d) (hA : A.PosSemidef) {B C : Mat d}
    (h : B ≤ C) : (A*B).trace.re ≤ (A*C).trace.re := by
  have htr := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg hA (Matrix.le_iff.mp h))).1
  change 0 ≤ (A*(C-B)).trace.re at htr
  simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using htr


























end Nonadditivity.Affinity

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# Channels

Finite-dimensional channels are complex-linear matrix maps equipped with
Choi-positive complete positivity and trace preservation data. Tensor products
of channels model parallel channel uses [HolevoGiovannetti2012QuantumChannels,
arxive.tex:965-974,1986-1993].
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x y

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]



namespace Channel



variable {c : Type w}
variable [Fintype c] [DecidableEq c]

































/-- The measurement channel applied to a state yields a diagonal classical state. -/
theorem measure_map_state_diagonal {y : Type x} [Fintype y] [DecidableEq y]
    (M : POVM y a) (rho : State a) :
    (measure M).map rho.matrix =
      Matrix.diagonal (fun y => (rho.matrix * M.effects y).trace) := by
  rw [measure_map]
  simpa using (Matrix.sum_single_eq_diagonal fun y => (rho.matrix * M.effects y).trace)





variable {c : Type w} {d : Type x}
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]













end Channel

namespace State

variable {c : Type w} [Fintype c] [DecidableEq c]







end State

namespace Channel

variable (Phi : Channel a b)







end Channel

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/













/-!
# Sandwiched Renyi alpha-to-one trace-log bridge

High-alpha curve, source-limit PSD-reference relative entropy, and trace-log
endpoint bridge declarations for sandwiched Renyi.
-/

section

open Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator UniformConvergence

namespace QIT

universe u v

noncomputable section



namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]





























































/-- The right-neighborhood filter `alpha -> 1+` is nontrivial on the subtype
`1 < alpha`. -/
theorem relativeEntropyHighAlphaRightToOne_neBot :
    Filter.NeBot relativeEntropyHighAlphaRightToOne := by
  unfold relativeEntropyHighAlphaRightToOne
  refine Filter.comap_neBot ?_
  intro t ht
  have hflt :
      t ∩ Set.Ioi (1 : Real) ∈ nhdsWithin (1 : Real) (Set.Ioi 1) := by
    exact Filter.inter_mem ht self_mem_nhdsWithin
  haveI : Filter.NeBot (nhdsWithin (1 : Real) (Set.Ioi 1)) :=
    nhdsWithin_Ioi_neBot (α := Real) (a := 1) (b := 1) le_rfl
  rcases Filter.nonempty_of_mem hflt with ⟨x, hx⟩
  exact ⟨⟨x, hx.2⟩, hx.1⟩































/-- On the unsupported branch, the source-limit and trace-log conventions both
return `+infty`. -/
theorem relativeEntropyPSDReferenceE_eq_traceLogE_of_not_supports
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    (hSupport : ¬ Matrix.Supports rho.matrix sigma) :
    relativeEntropyPSDReferenceE rho sigma hSigma =
      relativeEntropyPSDReferenceTraceLogE rho sigma hSigma := by
  rw [relativeEntropyPSDReferenceE_eq_top_of_not_supports rho hSigma hSupport,
    relativeEntropyPSDReferenceTraceLogE_eq_top_of_not_supports rho hSigma hSupport]

/-- If the high-`alpha` sandwiched Renyi curve has the source trace-log endpoint
on the supported branch, then the source-limit convention agrees with the
trace-log convention there. -/
theorem relativeEntropyPSDReferenceE_eq_traceLogE_of_supports_of_tendsto
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    (hSupport : Matrix.Supports rho.matrix sigma)
    (hEndpoint :
      Filter.Tendsto
        (sandwichedRenyiPSDReferenceHighAlphaCurve rho sigma hSigma)
        relativeEntropyHighAlphaRightToOne
        (nhds (relativeEntropyPSDReferenceTraceLogFinite rho sigma hSigma hSupport : EReal))) :
    relativeEntropyPSDReferenceE rho sigma hSigma =
      relativeEntropyPSDReferenceTraceLogE rho sigma hSigma := by
  haveI : Filter.NeBot relativeEntropyHighAlphaRightToOne :=
    relativeEntropyHighAlphaRightToOne_neBot
  rw [relativeEntropyPSDReferenceE_eq_limsup_of_supports rho hSigma hSupport,
    relativeEntropyPSDReferenceTraceLogE_eq_coe_of_supports rho hSigma hSupport]
  exact Filter.Tendsto.limsup_eq hEndpoint





/-- A pointwise endpoint theorem on the supported branch is enough to identify
the source-limit and trace-log conventions for all support cases. -/
theorem relativeEntropyPSDReferenceE_eq_traceLogE_of_supported_endpoint
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    (hEndpoint :
      ∀ hSupport : Matrix.Supports rho.matrix sigma,
        Filter.Tendsto
          (sandwichedRenyiPSDReferenceHighAlphaCurve rho sigma hSigma)
          relativeEntropyHighAlphaRightToOne
          (nhds (relativeEntropyPSDReferenceTraceLogFinite
            rho sigma hSigma hSupport : EReal))) :
    relativeEntropyPSDReferenceE rho sigma hSigma =
      relativeEntropyPSDReferenceTraceLogE rho sigma hSigma := by
  classical
  by_cases hSupport : Matrix.Supports rho.matrix sigma
  · exact relativeEntropyPSDReferenceE_eq_traceLogE_of_supports_of_tendsto
      rho hSigma hSupport (hEndpoint hSupport)
  · exact relativeEntropyPSDReferenceE_eq_traceLogE_of_not_supports
      rho hSigma hSupport

/-- The source-limit PSD-reference relative entropy agrees with the
source-facing trace-log support convention. -/
theorem relativeEntropyPSDReferenceE_eq_traceLogE
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef) :
    relativeEntropyPSDReferenceE rho sigma hSigma =
      relativeEntropyPSDReferenceTraceLogE rho sigma hSigma := by
  exact
    relativeEntropyPSDReferenceE_eq_traceLogE_of_supported_endpoint
      rho hSigma
      (fun hSupport =>
        sandwichedRenyiPSDReferenceHighAlphaCurve_tendsto_traceLogFinite_of_supports
          rho hSigma hSupport)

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
# Quantum relative entropy DPI bridge

Final trace-log relative entropy data-processing assembly from the Renyi
source-limit bridge and the trace-log endpoint convention.
-/

section

open Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator UniformConvergence

namespace QIT

universe u v

noncomputable section

namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- Trace-log DPI follows from the source-limit DPI once both endpoint bridge
equalities are available for the input and output pairs. -/
theorem relativeEntropyPSDReferenceTraceLogE_dataProcessing_channel_ge_of_eq_traceLogE
    {b : Type v} [Fintype b] [DecidableEq b]
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    (Phi : Channel a b)
    (hIn :
      relativeEntropyPSDReferenceE rho sigma hSigma =
        relativeEntropyPSDReferenceTraceLogE rho sigma hSigma)
    (hOut :
      relativeEntropyPSDReferenceE
          (Phi.applyState rho) (Phi.map sigma) (Phi.mapsPositive sigma hSigma) =
        relativeEntropyPSDReferenceTraceLogE
          (Phi.applyState rho) (Phi.map sigma) (Phi.mapsPositive sigma hSigma)) :
    relativeEntropyPSDReferenceTraceLogE rho sigma hSigma >=
      relativeEntropyPSDReferenceTraceLogE
        (Phi.applyState rho) (Phi.map sigma) (Phi.mapsPositive sigma hSigma) := by
  rw [← hIn, ← hOut]
  exact relativeEntropyPSDReferenceE_dataProcessing_channel_ge rho hSigma Phi



/-- Quantum relative entropy data processing in the source trace-log/support
convention for PSD references.

This is the Khatri--Wilde/Tomamichel source-level orientation: finite
trace-log branch on supported inputs and `+infty` otherwise. -/
theorem relativeEntropyPSDReferenceTraceLogE_dataProcessing_channel_ge
    {b : Type v} [Fintype b] [DecidableEq b]
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    (Phi : Channel a b) :
    relativeEntropyPSDReferenceTraceLogE rho sigma hSigma >=
      relativeEntropyPSDReferenceTraceLogE
        (Phi.applyState rho) (Phi.map sigma) (Phi.mapsPositive sigma hSigma) := by
  exact
    relativeEntropyPSDReferenceTraceLogE_dataProcessing_channel_ge_of_eq_traceLogE
      rho hSigma Phi
      (relativeEntropyPSDReferenceE_eq_traceLogE rho hSigma)
      (relativeEntropyPSDReferenceE_eq_traceLogE
        (Phi.applyState rho) (Phi.mapsPositive sigma hSigma))

/-- Quantum relative entropy data processing for the canonical state-state
relative entropy API. -/
theorem relativeEntropy_dataProcessing_channel_ge
    {b : Type v} [Fintype b] [DecidableEq b]
    (rho sigma : State a) (Phi : Channel a b) :
    rho.relativeEntropy sigma >=
      (Phi.applyState rho).relativeEntropy (Phi.applyState sigma) := by
  simpa [relativeEntropy, Channel.applyState] using
    relativeEntropyPSDReferenceTraceLogE_dataProcessing_channel_ge rho sigma.pos Phi

end State

end

end QIT

end

/-! Binary testing of a finite pair in nats, including singular references. -/
noncomputable section
namespace Nonadditivity.BinaryDPI
open Entropy QIT
open scoped Matrix MatrixOrder ComplexOrder
open Affinity (Mat)
variable {d : Type*} [Fintype d] [DecidableEq d]



private theorem supports (a b : QIT.State d) {K : ℝ} (hd : a.matrix ≤ K • b.matrix) :
    Matrix.Supports a.matrix b.matrix := by
  have H := Matrix.Supports.left_of_posSemidef_add a.pos (Matrix.le_iff.mp hd)
  rw [add_sub_cancel] at H
  intro v hv
  exact H v (by rw [Matrix.smul_mulVec, hv, smul_zero])

private theorem finite_formula (a b : QIT.State d) (h : Matrix.Supports a.matrix b.matrix) :
    a.relativeEntropy b = ((-a.vonNeumann -
      (a.matrix*cfc Real.log b.matrix).trace.re / Real.log 2 : ℝ) : EReal) := by
  rw [QIT.State.relativeEntropy_eq_coe_of_supports _ _ h]
  congr 1
  have he := QIT.State.vonNeumann_psdSupportCompressedState_eq a b.pos h
  have ht := QIT.State.trace_mul_psdSupportLog_eq_trace_mul_cfc_logZero a b.pos h
  have hf : (fun x : ℝ => if x = 0 then 0 else Real.log x) = Real.log := by
    funext x; split <;> simp_all
  rw [hf] at ht
  simp only [QIT.State.relativeEntropyPSDReferenceTraceLogFinite, he]
  change -a.vonNeumann - (psdSupportCompress b.matrix b.pos a.matrix * _).trace.re / Real.log 2 = _
  rw [ht]

theorem actual_relativeEntropy (a b : DensityMatrix d) {K : ℝ} (hd : a.matrix ≤ K • b.matrix) :
    (state a).relativeEntropy (state b) = ((Affinity.relativeEntropy a b / Real.log 2 : ℝ) : EReal) := by
  rw [finite_formula _ _ (supports (state a) (state b) hd)]
  congr 1
  have hlog : cfc Real.log b.matrix = Affinity.logState b := b.positive.isHermitian.cfc_eq _
  have he := FlagEntropy.toState_entropy a
  have hn : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Affinity.relativeEntropy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Affinity.same_log]
  change -(state a).vonNeumann - (a.matrix * cfc Real.log b.matrix).trace.re / Real.log 2 = _
  rw [hlog, sub_div]
  have he' : -(state a).vonNeumann = (∑ i, a.weights i * Real.log (a.weights i))/Real.log 2 := by
    apply (eq_div_iff hn.ne').2
    change (state a).vonNeumann * Real.log 2 = -(∑ i, a.weights i * Real.log (a.weights i)) at he
    linarith only [he]
  rw [he']



end Nonadditivity.BinaryDPI

end

/-! Binary testing of a finite pair in nats, including singular references. -/

open Nonadditivity
open Nonadditivity.BinaryDPI
open Entropy QIT
open scoped Matrix MatrixOrder ComplexOrder
open Affinity (Mat)
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution (a b : DensityMatrix d) {K B : ℝ} (hd : a.matrix ≤ K • b.matrix)
    (P : Mat d) (hP : 0 ≤ P) (hP1 : P ≤ 1) (hq : (b.matrix*P).trace.re ≤ B) :
    -(a.matrix*P).trace.re * Real.log B - Real.log 2 ≤ Affinity.relativeEntropy a b := by
  let M := QIT.POVM.binaryOfEffect P (Matrix.nonneg_iff_posSemidef.mp hP) hP1
  let Φ := QIT.Channel.measure M
  let A := Φ.applyState (state a)
  let R := Φ.applyState (state b)
  let t (c : DensityMatrix d) (u : Bool) := (c.matrix*M.effects u).trace.re
  have hpos (c : DensityMatrix d) (u : Bool) : 0 ≤ t c u := (RCLike.nonneg_iff.mp
    (AdjointPurity.trace_mul_nonneg c.positive (M.pos u))).1
  have dist (c : DensityMatrix d) : (Φ.applyState (state c)).matrix =
      Matrix.diagonal (fun u => (t c u : ℂ)) := by
    change (QIT.Channel.measure M).map (state c).matrix = _
    rw [QIT.Channel.measure_map_state_diagonal M (state c)]
    congr 1
    funext u
    apply Complex.ext
    · rfl
    · exact (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg c.positive (M.pos u))).2
  have hf (c : DensityMatrix d) : t c false = 1-t c true := by
    change (c.matrix*(1-P)).trace.re = 1 - (c.matrix*P).trace.re
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, c.normalized, Complex.sub_re]
    rfl
  have hm : A.matrix ≤ K • R.matrix := by
    have h := Φ.mapsPositive _ (Matrix.le_iff.mp hd)
    rw [map_sub, Φ.map.map_smul_of_tower] at h
    exact h
  have hdata := QIT.State.relativeEntropy_dataProcessing_channel_ge (state a) (state b) Φ
  rw [actual_relativeEntropy a b hd] at hdata
  change A.relativeEntropy R ≤ _ at hdata
  rw [finite_formula A R (supports A R hm), EReal.coe_le_coe_iff] at hdata
  have tr : (A.matrix*cfc Real.log R.matrix).trace.re =
      t a false * Real.log (t b false) + t a true * Real.log (t b true) := by
    rw [show A.matrix = _ from dist a, show R.matrix = _ from dist b,
      QIT.cfc_diagonal_ofReal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fintype.sum_bool]
    simp [← Complex.ofReal_mul, add_comm]
  rw [tr] at hdata
  have hlog := Real.log_pos one_lt_two
  have hs : A.vonNeumann ≤ 1 := by
    simpa [QIT.log2, hlog.ne'] using A.vonNeumann_le_log_card
  have hfalse : t a false * Real.log (t b false) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (hpos a false) (Real.log_nonpos (hpos b false) (by rw [hf]; linarith only [hpos b true]))
  have htrue : t a true * Real.log (t b true) ≤ t a true * Real.log B := by
    by_cases hz : t b true = 0
    · have hle := Affinity.trace_mono P (Matrix.nonneg_iff_posSemidef.mp hP) hd
      rw [Matrix.trace_mul_comm P a.matrix, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_mul_comm P b.matrix] at hle
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hle
      change t a true ≤ K*t b true at hle
      have ht : t a true = 0 := by rw [hz, mul_zero] at hle; exact le_antisymm hle (hpos a true)
      simp [ht]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log ((hpos b true).lt_of_ne (Ne.symm hz)) hq) (hpos a true)
  have H := (le_div_iff₀ hlog).mp hdata
  rw [sub_mul, div_mul_cancel₀ _ hlog.ne'] at H
  change -(t a true) * Real.log B - Real.log 2 ≤ _
  linarith only [H, hfalse, htrue, mul_le_mul_of_nonneg_right hs hlog.le]
