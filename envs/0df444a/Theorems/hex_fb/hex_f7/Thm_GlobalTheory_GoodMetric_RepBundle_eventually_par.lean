-- Prove2me | Theorems.hex_fb.hex_f7.Thm_GlobalTheory_GoodMetric_RepBundle_eventually_par
-- name    : GlobalTheory.GoodMetric.RepBundle.eventually_par
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:08:13.098191+00:00
-- url     : https://prove2.me/theorems/fbf76029-7921-5a8f-b87f-0efbd07b745c
-- title:
--   Rep Bundle: eventually par
-- statement:
--   The Rep Bundle construction uses the eventually par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPolyRepInducedBundleAndMetric.lean#L188-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPolyRepInducedBundleAndMetric.lean#L188-L197

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_42.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolyRepInducedBundleAndMetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry MvPolynomial GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Matrix ComplexOrder Topology ContDiff
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.RepBundle
open Filter
variable {ι : Type} {m : ι → ℕ} {F : Type} [Field F] {X : Var F} {σ : F →+* ℂ}
variable {y : CxPts X.str σ} {u v : CxPts X.str σ → ℂ}

theorem GlobalTheory.GoodMetric.RepBundle.eventually_par [Fintype ι] {g : Mat m X.Fn} (hg : Par 0 ((ratOf X).O (under y)).toSubring g) :
    ∀ᶠ z in 𝓝 y, Par 0 ((ratOf X).O (under z)).toSubring g := by sorry
