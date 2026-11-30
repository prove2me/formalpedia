-- Prove2me | Theorems.hex_e1.hex_fc.Thm_GroundTheory_Automorphic_ProdSmooth_exists_sum_conv
-- name    : GroundTheory.Automorphic.ProdSmooth.exists_sum_conv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:28:19.766256+00:00
-- url     : https://prove2.me/theorems/e1fc3fdd-564f-524a-be48-5362470fe63a
-- title:
--   Prod Smooth: exists sum conv
-- statement:
--   The Prod Smooth construction uses the exists sum conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicDixmierMalliavinProduct.lean#L331-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicDixmierMalliavinProduct.lean#L331-L401

import Mathlib
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_c1.hex_ae.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open Set MeasureTheory Measure Topology Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Automorphic.ProdSmooth
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {A : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
  {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G]

theorem GroundTheory.Automorphic.ProdSmooth.exists_sum_conv (h : IsExpLieAlgebra A 𝔤) (e : G ≃ₜ* A × B) (μ : Measure G)
    [μ.IsHaarMeasure] (f : CompactlySupportedContinuousMap G ℂ) (hf : IsSmooth h e f) :
    ∃ (n : ℕ) (φ ψ : Fin n → CompactlySupportedContinuousMap G ℂ),
      (∀ i, IsSmooth h e (φ i) ∧ IsSmooth h e (ψ i)) ∧ f = ∑ i, conv μ (φ i) (ψ i) := by sorry
