-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_marginalA_ge_of_localRightUnitary_twirling
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:57:51.017324+00:00
-- url     : https://prove2.me/submissions/13ead1c1-4c74-466b-bdec-cebcf12b5e4c

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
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
import Mathlib.Data.Fintype.Basic
import Theorems.hex_f5.hex_61.Thm_QIT_State_sandwichedRenyiInner_self_eq_rpow
import Theorems.hex_dd.hex_36.Thm_QIT_State_sandwichedRenyiQ_kronecker
import Theorems.hex_1e.hex_8c.Thm_QIT_State_sandwichedRenyiQ_localRightUnitary_weightedAverage_ge
import Theorems.hex_e9.hex_fd.Thm_QIT_State_state_rpow_one_div_psdTracePower_eq_one
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/









/-!
# Quantum Renyi divergences

Petz and sandwiched Renyi divergences defined via `CFC.rpow`, plus their
tensor-power additivity under `State.prod` (Kronecker product). This is the
FQAEP engine layer — the Renyi family is the workhorse of the finite-N AEP
and one-shot decoupling bounds.

The definitions expose positive-definite input witnesses and order-domain
witnesses `0 < α`, `α ≠ 1` as API preconditions. The witnesses are not
computationally used by `CFC.rpow`, but they keep downstream theorem
statements aligned with the mathematical domain.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a b : Type u} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

















namespace Classical



end Classical

namespace State



































































/-- The matrix-level `Q` functional specializes to the existing
`sandwichedRenyiInner` power trace on normalized states. -/
theorem sandwichedRenyiQ_eq_psdTracePower_inner
    (ρ σ : State a) (α : ℝ) :
    sandwichedRenyiQ ρ.matrix σ.matrix ρ.pos σ.pos α =
      psdTracePower (sandwichedRenyiInner ρ σ α)
        (sandwichedRenyiInner_posSemidef ρ σ α) α := by
  unfold sandwichedRenyiQ sandwichedRenyiInner psdTracePower
  rfl

























































end State

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Canonical maximally mixed states

The normalized maximally mixed state and its state-level matrix, positivity,
marginal, and square-root identities live here so that protocol and entropy
modules can consume them without owning the construction.
-/

section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

namespace QIT

universe u v

noncomputable section

namespace State

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]





/-- The canonical maximally mixed state is positive definite on a nonempty
finite system. -/
theorem maximallyMixed_posDef [Nonempty a] :
    (maximallyMixed a).matrix.PosDef := by
  rw [maximallyMixed_matrix]
  have hcard_pos : 0 < ((Fintype.card a : ℝ)⁻¹) := by
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance)
  have hcardC_pos : (0 : ℂ) < (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast hcard_pos
  simpa using
    (Matrix.PosDef.smul (Matrix.PosDef.one : (1 : CMatrix a).PosDef) hcardC_pos)





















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
# Sandwiched Renyi DPI domain support

Finite/PSD domain APIs, interpolation kernels, MatrixMap support, classical
finite-channel power inequalities, and dual-parameter algebra.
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

section ComplexInterpolation











end ComplexInterpolation



































namespace MatrixMap

section L2OperatorEndpoint

open scoped Matrix.Norms.L2Operator





















end L2OperatorEndpoint





















end MatrixMap

section ClassicalPower

variable {ι : Type*} [Fintype ι]















end ClassicalPower

namespace Classical









end Classical

namespace State













/-- The PSD-friendly low-`α` `Q` functional is normalized on equal states.

This is the `Q_α(ω,ω)=1` factor needed when local-unitary twirling produces a
common maximally mixed tensor factor. -/
theorem sandwichedRenyiQ_state_self
    (σ : State a) (hσ : σ.matrix.PosDef)
    (α : ℝ) (hα_pos : 0 < α) :
    sandwichedRenyiQ σ.matrix σ.matrix σ.pos σ.pos α = 1 := by
  rw [sandwichedRenyiQ_eq_psdTracePower_inner]
  simpa [sandwichedRenyiInner_self_eq_rpow σ hσ α (ne_of_gt hα_pos), psdTracePower]
    using state_rpow_one_div_psdTracePower_eq_one σ hσ α hα_pos

/-- The maximally mixed tensor factor contributes unit `Q` mass. -/
theorem sandwichedRenyiQ_maximallyMixed_self [Nonempty a]
    (α : ℝ) (hα_pos : 0 < α) :
    sandwichedRenyiQ
      (maximallyMixed a).matrix (maximallyMixed a).matrix
      (maximallyMixed a).pos (maximallyMixed a).pos α = 1 :=
  sandwichedRenyiQ_state_self (maximallyMixed a)
    (maximallyMixed_posDef (a := a)) α hα_pos

/-- Tensoring both arguments with the same maximally mixed state leaves the
low-`α` `Q` functional unchanged.

This is the normalization side of the local-unitary twirling route for partial
trace monotonicity. -/
theorem sandwichedRenyiQ_kronecker_maximallyMixed_right [Nonempty b]
    {ρ σ : CMatrix a} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (α : ℝ) (hα_half : 1 / 2 < α) (hα_lt_one : α < 1) :
    sandwichedRenyiQ
        (Matrix.kronecker ρ (maximallyMixed b).matrix)
        (Matrix.kronecker σ (maximallyMixed b).matrix)
        (hρ.kronecker (maximallyMixed b).pos)
        (hσ.kronecker (maximallyMixed b).pos) α =
      sandwichedRenyiQ ρ σ hρ hσ α := by
  have hα_pos : 0 < α := by linarith
  have hα_nonneg : 0 ≤ α := le_of_lt hα_pos
  have hs_nonneg : 0 ≤ (1 - α) / (2 * α) := by
    have hnum : 0 ≤ 1 - α := le_of_lt (sub_pos.mpr hα_lt_one)
    have hden : 0 ≤ 2 * α := by positivity
    exact div_nonneg hnum hden
  rw [sandwichedRenyiQ_kronecker hρ hσ (maximallyMixed b).pos
    (maximallyMixed b).pos α hs_nonneg hα_nonneg]
  rw [sandwichedRenyiQ_maximallyMixed_self (a := b) α hα_pos]
  ring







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
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/

section

open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



namespace State

open RenyiDPI.Statement













































































































































































































































/-- Congruence for the PSD-friendly `Q` functional under equality of its two
matrix arguments.  This small helper keeps dependent PSD witnesses out of
larger rewrites such as finite twirling identities. -/
theorem sandwichedRenyiQ_congr
    {ρ ρ' σ σ' : CMatrix a}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ' : ρ'.PosSemidef) (hσ' : σ'.PosSemidef)
    (hρeq : ρ = ρ') (hσeq : σ = σ') (α : ℝ) :
    sandwichedRenyiQ ρ σ hρ hσ α =
      sandwichedRenyiQ ρ' σ' hρ' hσ' α := by
  subst ρ'
  subst σ'
  rfl













































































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
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



open QIT
open QIT.State

open RenyiDPI.Statement

theorem solution
    {b : Type v} [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b]
    {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (U : ι → Matrix.unitaryGroup b ℂ)
    {ρ σ : CMatrix (Prod a b)}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i)
    (hw_sum : ∑ i ∈ s, w i = 1)
    (hTwirlρ :
      (∑ i ∈ s, (w i : ℂ) •
        ((localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * ρ *
          star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)))) =
        Matrix.kronecker (partialTraceB ρ) (maximallyMixed b).matrix)
    (hTwirlσ :
      (∑ i ∈ s, (w i : ℂ) •
        ((localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * σ *
          star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)))) =
        Matrix.kronecker (partialTraceB σ) (maximallyMixed b).matrix) :
    sandwichedRenyiQ ρ σ hρ hσ α ≤
      sandwichedRenyiQ
        (partialTraceB ρ) (partialTraceB σ)
        (partialTraceB_posSemidef hρ)
        (partialTraceB_posSemidef hσ)
        α := by
  classical
  have htwirl :=
    sandwichedRenyiQ_localRightUnitary_weightedAverage_ge
      (a := a) (b := b) s w U hρ hσ hα_half hα_lt_one
      hw_nonneg hw_sum
  have hsum_tensor :
      sandwichedRenyiQ
        (∑ i ∈ s, (w i : ℂ) •
          ((localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * ρ *
            star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b))))
        (∑ i ∈ s, (w i : ℂ) •
          ((localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * σ *
            star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b))))
        (cMatrix_finset_weightedSum_posSemidef s w
          (fun i =>
            (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * ρ *
              star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)))
          (by
            intro i hi
            simpa using
              posSemidef_unitary_conj hρ (localRightUnitary (a := a) (U i))⁻¹)
          hw_nonneg)
        (cMatrix_finset_weightedSum_posSemidef s w
          (fun i =>
            (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * σ *
              star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)))
          (by
            intro i hi
            simpa using
              posSemidef_unitary_conj hσ (localRightUnitary (a := a) (U i))⁻¹)
          hw_nonneg)
        α =
      sandwichedRenyiQ
        (Matrix.kronecker (partialTraceB ρ) (maximallyMixed b).matrix)
        (Matrix.kronecker (partialTraceB σ) (maximallyMixed b).matrix)
        ((partialTraceB_posSemidef hρ).kronecker (maximallyMixed b).pos)
        ((partialTraceB_posSemidef hσ).kronecker (maximallyMixed b).pos)
        α :=
    sandwichedRenyiQ_congr
      (cMatrix_finset_weightedSum_posSemidef s w
        (fun i =>
          (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * ρ *
            star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)))
        (by
          intro i hi
          simpa using
            posSemidef_unitary_conj hρ (localRightUnitary (a := a) (U i))⁻¹)
        hw_nonneg)
      (cMatrix_finset_weightedSum_posSemidef s w
        (fun i =>
          (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * σ *
            star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)))
        (by
          intro i hi
          simpa using
            posSemidef_unitary_conj hσ (localRightUnitary (a := a) (U i))⁻¹)
        hw_nonneg)
      ((partialTraceB_posSemidef hρ).kronecker (maximallyMixed b).pos)
      ((partialTraceB_posSemidef hσ).kronecker (maximallyMixed b).pos)
      hTwirlρ hTwirlσ α
  have htensor :
      sandwichedRenyiQ
        (Matrix.kronecker (partialTraceB ρ) (maximallyMixed b).matrix)
        (Matrix.kronecker (partialTraceB σ) (maximallyMixed b).matrix)
        ((partialTraceB_posSemidef hρ).kronecker (maximallyMixed b).pos)
        ((partialTraceB_posSemidef hσ).kronecker (maximallyMixed b).pos)
        α =
      sandwichedRenyiQ
        (partialTraceB ρ) (partialTraceB σ)
        (partialTraceB_posSemidef hρ)
        (partialTraceB_posSemidef hσ)
        α :=
    sandwichedRenyiQ_kronecker_maximallyMixed_right
      (partialTraceB_posSemidef hρ) (partialTraceB_posSemidef hσ)
      α hα_half hα_lt_one
  exact htwirl.trans_eq (hsum_tensor.trans htensor)
