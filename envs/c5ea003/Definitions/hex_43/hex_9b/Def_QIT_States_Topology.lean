-- Prove2me | Definitions.hex_43.hex_9b.Def_QIT_States_Topology
-- name    : QIT_States_Topology
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:03:17.423394+00:00
-- url     : https://prove2.me/theorems/439b8f19-c82c-5188-944b-fe82bf3fe6dd
-- title:
--   Topology for finite-dimensional states and pure vectors
-- statement:
--   This module contains the canonical finite-dimensional topology attached to
--   density states and normalized pure vectors.  High-level information-theoretic
--   modules should import this surface rather than introduce these global
--   instances themselves.
--
--   The matrix-level normalized-state domain. States carry the topology induced by their density matrices. The matrix-level normalized-state domain is compact.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Topology.lean

import Definitions.hex_cf.hex_71.Def_QIT_States_SubnormalizedTopology
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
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
import Definitions.hex_28.hex_df.Def_QIT_States_Purification_Uhlmann

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/








/-!
# Topology for finite-dimensional states and pure vectors

This module contains the canonical finite-dimensional topology attached to
density states and normalized pure vectors.  High-level information-theoretic
modules should import this surface rather than introduce these global
instances themselves.
-/


open scoped ComplexOrder MatrixOrder
open Matrix

namespace QIT

universe u v

noncomputable section

namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The matrix-level normalized-state domain. -/
def stateMatrixSet (a : Type u) [Fintype a] : Set (CMatrix a) :=
  {M | M.PosSemidef ∧ M.trace = 1}



/-- States carry the topology induced by their density matrices. -/
instance instTopologicalSpace : TopologicalSpace (State a) :=
  TopologicalSpace.induced State.matrix inferInstance



 theorem matrix_injective :
    Function.Injective (fun ρ : State a => ρ.matrix) := by
  intro ρ σ hρσ
  exact ext hρσ

theorem isEmbedding_matrix :
    Topology.IsEmbedding (fun ρ : State a => ρ.matrix) :=
  Function.Injective.isEmbedding_induced QIT.State.matrix_injective

/-- The matrix-level normalized-state domain is compact. -/
theorem stateMatrixSet_isCompact :
    IsCompact (stateMatrixSet a) := by
  have hsubcompact :
      IsCompact (SubnormalizedState.subnormalizedMatrixSet a) :=
    SubnormalizedState.subnormalizedMatrixSet_isCompact (a := a)
  have htrace_closed : IsClosed ({M : CMatrix a | M.trace = 1} : Set (CMatrix a)) := by
    exact isClosed_eq (Continuous.matrix_trace continuous_id) continuous_const
  have hset :
      stateMatrixSet a =
        SubnormalizedState.subnormalizedMatrixSet a ∩ {M : CMatrix a | M.trace = 1} := by
    ext M
    constructor
    · rintro ⟨hMpos, hMtrace⟩
      constructor
      · exact ⟨hMpos, by rw [hMtrace]; norm_num⟩
      · exact hMtrace
    · rintro ⟨hMsub, hMtrace⟩
      exact ⟨hMsub.1, hMtrace⟩
  rw [hset]
  exact hsubcompact.inter_right htrace_closed

 theorem matrix_image_univ :
    (fun ρ : State a => ρ.matrix) '' Set.univ =
      stateMatrixSet a := by
  ext M
  constructor
  · rintro ⟨ρ, -, rfl⟩
    exact ⟨ρ.pos, ρ.trace_eq_one⟩
  · intro hM
    refine ⟨⟨M, hM.1, hM.2⟩, Set.mem_univ _, rfl⟩

/-- The full type of finite-dimensional normalized states is compact. -/
theorem isCompact_univ :
    IsCompact (Set.univ : Set (State a)) := by
  rw [isEmbedding_matrix.isCompact_iff]
  rw [QIT.State.matrix_image_univ]
  exact stateMatrixSet_isCompact (a := a)

/-- Normalized states form a compact space in the density-matrix topology. -/
instance instCompactSpace : CompactSpace (State a) :=
  isCompact_univ_iff.mp isCompact_univ







variable {b : Type v} [Fintype b] [DecidableEq b]





end State

namespace PureVector

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- Pure vectors carry the topology induced by their amplitudes. -/
instance instTopologicalSpace : TopologicalSpace (PureVector a) :=
  TopologicalSpace.induced PureVector.amp inferInstance

/-- The amplitude projection from normalized pure vectors is continuous. -/
@[fun_prop]
theorem continuous_amp : Continuous (fun ψ : PureVector a => ψ.amp) :=
  continuous_induced_dom

omit [Fintype a] [DecidableEq a] in
/-- The rank-one matrix kernel depends continuously on the amplitude vector. -/
theorem rankOneMatrix_continuous : Continuous (fun ψ : a → ℂ => rankOneMatrix ψ) := by
  refine continuous_pi ?_
  intro i
  refine continuous_pi ?_
  intro j
  simp only [rankOneMatrix_apply]
  exact (continuous_apply i).mul (continuous_star.comp (continuous_apply j))



/-- The amplitude vectors underlying normalized pure vectors. -/
 def normalizedAmplitudeSet (a : Type u) [Fintype a] : Set (a → ℂ) :=
  {ψ | (rankOneMatrix ψ).trace = 1}

omit [DecidableEq a] in
 theorem trace_eq_sum_norm_sq {ψ : a → ℂ}
    (hψ : (rankOneMatrix ψ).trace = 1) :
    ∑ i, ‖ψ i‖ ^ 2 = (1 : ℝ) := by
  have hre := congrArg Complex.re hψ
  rw [rankOneMatrix_trace] at hre
  simp [dotProduct] at hre
  calc
    ∑ i, ‖ψ i‖ ^ 2 =
        ∑ i, ((ψ i).re * (ψ i).re + (ψ i).im * (ψ i).im) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Complex.sq_norm, Complex.normSq_apply]
    _ = 1 := hre

omit [DecidableEq a] in
 theorem norm_le_one_of_mem_normalizedAmplitudeSet
    {ψ : a → ℂ} (hψ : ψ ∈ QIT.PureVector.normalizedAmplitudeSet a) (i : a) :
    ‖ψ i‖ ≤ 1 := by
  have hsum : ∑ j, ‖ψ j‖ ^ 2 = (1 : ℝ) :=
    QIT.PureVector.trace_eq_sum_norm_sq hψ
  have hsingle : ‖ψ i‖ ^ 2 ≤ ∑ j, ‖ψ j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (‖ψ j‖)) (Finset.mem_univ i)
  have hsquare : ‖ψ i‖ ^ 2 ≤ 1 := by simpa [hsum] using hsingle
  exact (sq_le_one_iff₀ (norm_nonneg (ψ i))).mp hsquare

omit [DecidableEq a] in
 theorem normalizedAmplitudeSet_isClosed :
    IsClosed (QIT.PureVector.normalizedAmplitudeSet a) := by
  unfold QIT.PureVector.normalizedAmplitudeSet
  exact isClosed_eq (Continuous.matrix_trace rankOneMatrix_continuous) continuous_const

omit [DecidableEq a] in
 theorem normalizedAmplitudeSet_isBounded :
    Bornology.IsBounded (QIT.PureVector.normalizedAmplitudeSet a) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : a → ℂ)]
  refine ⟨1, ?_⟩
  intro ψ hψ
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  exact QIT.PureVector.norm_le_one_of_mem_normalizedAmplitudeSet hψ i

omit [DecidableEq a] in
 theorem normalizedAmplitudeSet_isCompact :
    IsCompact (QIT.PureVector.normalizedAmplitudeSet a) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨QIT.PureVector.normalizedAmplitudeSet_isClosed, QIT.PureVector.normalizedAmplitudeSet_isBounded⟩

 def ampSubtypeEquiv :
    PureVector a ≃ {ψ : a → ℂ // ψ ∈ QIT.PureVector.normalizedAmplitudeSet a} where
  toFun ψ := ⟨ψ.amp, ψ.trace_rankOne_eq_one⟩
  invFun ψ := ⟨ψ.1, ψ.2⟩
  left_inv ψ := by
    cases ψ
    rfl
  right_inv ψ := by
    cases ψ
    rfl

 noncomputable def ampSubtypeHomeomorph :
    PureVector a ≃ₜ {ψ : a → ℂ // ψ ∈ QIT.PureVector.normalizedAmplitudeSet a} where
  toEquiv := QIT.PureVector.ampSubtypeEquiv
  continuous_toFun := PureVector.continuous_amp.subtype_mk fun ψ => ψ.trace_rankOne_eq_one
  continuous_invFun := by
    rw [continuous_induced_rng]
    change Continuous fun ψ : {ψ : a → ℂ // ψ ∈ QIT.PureVector.normalizedAmplitudeSet a} => ψ.1
    exact continuous_subtype_val

/-- Finite-dimensional normalized pure vectors form a compact space. -/
instance instCompactSpace : CompactSpace (PureVector a) := by
  haveI : CompactSpace {ψ : a → ℂ // ψ ∈ QIT.PureVector.normalizedAmplitudeSet a} :=
    isCompact_iff_compactSpace.mp QIT.PureVector.normalizedAmplitudeSet_isCompact
  exact QIT.PureVector.ampSubtypeHomeomorph.symm.compactSpace

end PureVector

end

end QIT


