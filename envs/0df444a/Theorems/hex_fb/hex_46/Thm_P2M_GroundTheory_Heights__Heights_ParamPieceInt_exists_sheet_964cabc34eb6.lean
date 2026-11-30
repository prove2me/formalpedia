-- Prove2me | Theorems.hex_fb.hex_46.Thm_P2M_GroundTheory_Heights__Heights_ParamPieceInt_exists_sheet_964cabc34eb6
-- name    : P2M_GroundTheory_Heights__Heights_ParamPieceInt_exists_sheet_964cabc34eb6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T04:14:32.829774+00:00
-- url     : https://prove2.me/theorems/fb46b626-b7f2-4365-858d-d0bda03e0328
-- title:
--   P2 M Ground Theory Heights  Heights Param Piece Int exists sheet 964cabc34eb6: P2 M Ground Theory Heights  Heights Param Piece Int exists sheet 964cabc34eb6
-- statement:
--   The P2 M Ground Theory Heights  Heights Param Piece Int exists sheet 964cabc34eb6 construction uses the P2 M Ground Theory Heights  Heights Param Piece Int exists sheet 964cabc34eb6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PParamPieceInt.lean#L39-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PParamPieceInt.lean#L39-L132

import Mathlib
import Definitions.hex_9b.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StParamPieceInt
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_5a.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_OsgoodSeparate
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_7b.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PParamPieceInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.ParamPieceInt
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ParamPieceInt_exists_sheet_964cabc34eb6 {W : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    {σ : (Fin d → ℂ) → Fin n → ℂ} {r r' : ℝ} {N : Set (Fin n → ℂ)}
    (hσ : DifferentiableOn ℂ σ (Metric.ball 0 r)) (hinj : Set.InjOn σ (Metric.ball 0 r))
    (hN : IsOpen N) (hrr : r' < r)
    (hprop : ∀ w ∈ Metric.ball (0 : Fin d → ℂ) r, σ w ∈ N → σ w ∈ zeroSet W ∧ ‖w‖ ≤ r')
    (hcov : zeroSet W ∩ N ⊆ σ '' Metric.ball 0 r)
    {w : Fin d → ℂ} (hw : w ∈ Metric.ball 0 r) (hwN : σ w ∈ N)
    (hdet : LinearMap.det (fderiv ℂ (fun v => A *ᵥ σ v) w : (Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ) ≠ 0) :
    ∃ s : (Fin d → ℂ) → Fin n → ℂ, IsSheetAt W A (σ w) s ∧
      ∀ᶠ v in 𝓝 w, s (A *ᵥ σ v) = σ v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ParamPieceInt».«exists_sheet» := P2M_GroundTheory_Heights__Heights_ParamPieceInt_exists_sheet_964cabc34eb6
