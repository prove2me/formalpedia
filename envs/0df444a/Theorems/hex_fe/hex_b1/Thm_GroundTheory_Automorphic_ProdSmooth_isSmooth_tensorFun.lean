-- Prove2me | Theorems.hex_fe.hex_b1.Thm_GroundTheory_Automorphic_ProdSmooth_isSmooth_tensorFun
-- name    : GroundTheory.Automorphic.ProdSmooth.isSmooth_tensorFun
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:33.279734+00:00
-- url     : https://prove2.me/theorems/feb1ce9a-224b-5061-bbd9-041fd85ec219
-- title:
--   Prod Smooth: is Smooth tensor Fun
-- statement:
--   The Prod Smooth construction uses the is Smooth tensor Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicDixmierMalliavinProduct.lean#L279-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicDixmierMalliavinProduct.lean#L279-L290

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

theorem GroundTheory.Automorphic.ProdSmooth.isSmooth_tensorFun (h : IsExpLieAlgebra A 𝔤) (e : G ≃ₜ* A × B) {u : A → ℂ}
    (hu : letI := h.chartedSpace; ContMDiff 𝓘(ℝ, 𝔤) 𝓘(ℝ, ℂ) ∞ u) (V : Subgroup B)
    (hVo : IsOpen (V : Set B)) (hVc : IsCompact (V : Set B)) (b : B) :
    IsSmooth h e (tensorFun e u (cosetInd V b)) := by sorry
