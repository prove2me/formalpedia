-- Prove2me | solution 1 for QIT.mutualInformation_dataProcessing_local_channels_ge_of_traceLog_bridge
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:57:56.731124+00:00
-- url     : https://prove2.me/submissions/f669e6d8-8d67-4e8e-a4e8-6285a8ddaf89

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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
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
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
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
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic
import Theorems.hex_71.hex_73.Thm_QIT_State_marginalA_applyState_prod
import Theorems.hex_8d.hex_ba.Thm_QIT_State_marginalB_applyState_prod
import Theorems.hex_bc.hex_43.Thm_QIT_State_relativeEntropyPSDReferenceE_dataProcessing_channel_ge
import Theorems.hex_c8.hex_33.Thm_QIT_State_sandwichedRenyiPSDReferenceHighAlphaCurve_tendsto_traceLogFinite_of_supports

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







































variable {c : Type w} {d : Type x}
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]





/-- The product channel acts componentwise on Kronecker products of matrices. -/
theorem prod_map_kronecker (Phi : Channel a b) (Psi : Channel c d)
    (X : CMatrix a) (Y : CMatrix c) :
    (prod Phi Psi).map (Matrix.kronecker X Y) =
      Matrix.kronecker (Phi.map X) (Psi.map Y) :=
  MatrixMap.kron_apply_kronecker Phi.map Psi.map X Y

/-- A product channel sends product states to product states. This derived lemma
follows from the product-channel action law and the product-state definition
[Wilde2011Qst, qit-notes.tex:7294-7299]. -/
theorem applyState_prod (Phi : Channel a b) (Psi : Channel c d)
    (rho : State a) (sigma : State c) :
    (Phi.prod Psi).applyState (rho.prod sigma) = (Phi.applyState rho).prod (Psi.applyState sigma) := by
  apply State.ext
  change (Phi.prod Psi).map (Matrix.kronecker rho.matrix sigma.matrix) =
    Matrix.kronecker (Phi.map rho.matrix) (Psi.map sigma.matrix)
  exact prod_map_kronecker Phi Psi rho.matrix sigma.matrix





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

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/








/-!
# Mutual information data processing

This module develops the local-channel rewrite layer needed for the
Khatri--Wilde quantum mutual information data-processing statement
[KhatriWilde2024Principles, Chapters/entropies.tex:1081-1130].
-/

section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x y z

noncomputable section

namespace Matrix

variable {α : Type u} [Fintype α] [DecidableEq α]







end Matrix

namespace Channel

variable {α : Type u} [Fintype α] [DecidableEq α]



end Channel

namespace State

variable {a : Type u} {b : Type v} {c : Type w} {d : Type x}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

























/-- Product channels send the product of input marginals to the product of
output marginals. -/
theorem applyState_prod_marginals
    (ρ : State (Prod a b)) (Φ : Channel a c) (Ψ : Channel b d) :
    (Φ.prod Ψ).applyState (ρ.marginalA.prod ρ.marginalB) =
      (((Φ.prod Ψ).applyState ρ).marginalA).prod
        (((Φ.prod Ψ).applyState ρ).marginalB) := by
  rw [Channel.applyState_prod]
  rw [marginalA_applyState_prod, marginalB_applyState_prod]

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
# Mutual information data processing

This module develops the local-channel rewrite layer needed for the
Khatri--Wilde quantum mutual information data-processing statement
[KhatriWilde2024Principles, Chapters/entropies.tex:1081-1130].
-/



open scoped ComplexOrder MatrixOrder

open QIT

universe u v w x y z



namespace QIT.Matrix

variable {α : Type u} [Fintype α] [DecidableEq α]







end QIT.Matrix

namespace QIT.Channel

variable {α : Type u} [Fintype α] [DecidableEq α]



end QIT.Channel

namespace QIT.State

variable {a : Type u} {b : Type v} {c : Type w} {d : Type x}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]



























end QIT.State

theorem solution
    {a : Type u} {b : Type v} {c : Type w} {d : Type x}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ρ : State (Prod a b)) (Φ : Channel a c) (Ψ : Channel b d)
    (hIn :
      ρ.relativeEntropy (ρ.marginalA.prod ρ.marginalB) =
        (mutualInformation ρ : EReal))
    (hOut :
      ((Φ.prod Ψ).applyState ρ).relativeEntropy
          ((((Φ.prod Ψ).applyState ρ).marginalA).prod
            (((Φ.prod Ψ).applyState ρ).marginalB)) =
        (mutualInformation ((Φ.prod Ψ).applyState ρ) : EReal)) :
    mutualInformation ρ ≥ mutualInformation ((Φ.prod Ψ).applyState ρ) := by
  classical
  let τ : State (Prod a b) := ρ.marginalA.prod ρ.marginalB
  let ω : State (Prod c d) := (Φ.prod Ψ).applyState ρ
  have hτstate :
      (Φ.prod Ψ).applyState τ = ω.marginalA.prod ω.marginalB := by
    simpa [τ, ω] using
      State.applyState_prod_marginals ρ Φ Ψ
  have hOut' :
      ω.relativeEntropy ((Φ.prod Ψ).applyState τ) =
        (mutualInformation ω : EReal) := by
    simpa [τ, ω, hτstate] using hOut
  have hDPI :
      ω.relativeEntropy ((Φ.prod Ψ).applyState τ) ≤
        ρ.relativeEntropy τ := by
    exact State.relativeEntropy_dataProcessing_channel_ge ρ τ (Φ.prod Ψ)
  have hE :
      (mutualInformation ω : EReal) ≤ (mutualInformation ρ : EReal) := by
    simpa [τ, hIn, hOut'] using hDPI
  exact EReal.coe_le_coe_iff.mp hE
