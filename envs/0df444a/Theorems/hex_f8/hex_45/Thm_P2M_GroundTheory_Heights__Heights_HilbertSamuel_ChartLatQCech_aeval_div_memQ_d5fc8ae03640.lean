-- Prove2me | Theorems.hex_f8.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_aeval_div_memQ_d5fc8ae03640
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_aeval_div_memQ_d5fc8ae03640
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:31:36.93915+00:00
-- url     : https://prove2.me/theorems/f845ae8f-4a9a-53b3-88ee-74928f745c39
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech aeval div mem Q d5fc8ae03640: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech aeval div mem Q d5fc8ae03640
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech aeval div mem Q d5fc8ae03640 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech aeval div mem Q d5fc8ae03640 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L221-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L221-L239

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_aeval_div_memQ_d5fc8ae03640 (c : ∀ k, ι k) {g : MRingOver ℚ ι} {d : K → ℕ} (hg : IsMultiHomog g d) :
    aeval y g / ∏ k, y ⟨k, c k⟩ ^ d k ∈ chartRingQ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«aeval_div_memQ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_aeval_div_memQ_d5fc8ae03640
