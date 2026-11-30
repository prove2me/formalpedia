-- Prove2me | Theorems.hex_ee.hex_df.Thm_P2M_GroundTheory_Heights__Heights_SheetAreaCompare_exists_sheet_nhds_3a65cabffced
-- name    : P2M_GroundTheory_Heights__Heights_SheetAreaCompare_exists_sheet_nhds_3a65cabffced
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:15:10.974635+00:00
-- url     : https://prove2.me/theorems/eedf8981-4196-5d23-9bb1-ec62212236db
-- title:
--   P2 M Ground Theory Heights  Heights Sheet Area Compare exists sheet nhds 3a65cabffced: P2 M Ground Theory Heights  Heights Sheet Area Compare exists sheet nhds 3a65cabffced
-- statement:
--   The P2 M Ground Theory Heights  Heights Sheet Area Compare exists sheet nhds 3a65cabffced construction uses the P2 M Ground Theory Heights  Heights Sheet Area Compare exists sheet nhds 3a65cabffced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetAreaCompare.lean#L54-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetAreaCompare.lean#L54-L71

import Mathlib
import Definitions.hex_61.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetAreaCompare
import Definitions.hex_ea.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetImageArea
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_b9.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PProjectionFormula
import Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Theorems.hex_25.hex_89.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_exists_sheet_nhds_e78e98ed3372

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
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.SheetAreaCompare
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SheetAreaCompare_exists_sheet_nhds_3a65cabffced {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    (x : Fin n → ℂ) :
    ∃ (s : (Fin d → ℂ) → Fin n → ℂ) (U : Set (Fin d → ℂ)) (W : Set (Fin n → ℂ)),
      IsOpen U ∧ IsOpen W ∧ DifferentiableOn ℂ s U ∧ (∀ y ∈ U, A *ᵥ s y = y ∧ s y ∈ zeroSet J) ∧
      (∀ x' ∈ zeroSet J ∩ W, A *ᵥ x' ∈ U ∧ IsSheetAt J A x' s) ∧
      ((∃ s, IsSheetAt J A x s) → x ∈ W) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SheetAreaCompare».«exists_sheet_nhds» := P2M_GroundTheory_Heights__Heights_SheetAreaCompare_exists_sheet_nhds_3a65cabffced
