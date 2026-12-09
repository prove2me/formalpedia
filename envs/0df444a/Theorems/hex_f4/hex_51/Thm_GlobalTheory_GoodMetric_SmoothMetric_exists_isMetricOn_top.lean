-- Prove2me | Theorems.hex_f4.hex_51.Thm_GlobalTheory_GoodMetric_SmoothMetric_exists_isMetricOn_top
-- name    : GlobalTheory.GoodMetric.SmoothMetric.exists_isMetricOn_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T00:12:30.608019+00:00
-- url     : https://prove2.me/theorems/f451305a-50c2-50cf-9cc8-dfc3ab574ba4
-- title:
--   Smooth Metric: exists is Metric On top
-- statement:
--   The Smooth Metric construction uses the exists is Metric On top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmoothHermitianMetricProjectiveVariety.lean#L81-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmoothHermitianMetricProjectiveVariety.lean#L81-L151

import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_b2.hex_81.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Partition
import Definitions.hex_2a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmoothHermitianMetricProjectiveVariety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry MvPolynomial GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
set_option autoImplicit false
noncomputable section
open Topology Filter
open scoped ContDiff Matrix ComplexOrder
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.SmoothMetric

theorem GlobalTheory.GoodMetric.SmoothMetric.exists_isMetricOn_top : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X : Var F) (ι : Type) [Fintype ι] (m : ι → ℕ)
    (E : Fr (ratOf X) m 0), ∃ H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ, IsMetricOn E ⊤ H := by sorry
