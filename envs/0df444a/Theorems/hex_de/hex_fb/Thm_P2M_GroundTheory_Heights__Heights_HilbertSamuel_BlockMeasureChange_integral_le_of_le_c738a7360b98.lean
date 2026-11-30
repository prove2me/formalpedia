-- Prove2me | Theorems.hex_de.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_integral_le_of_le_c738a7360b98
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_integral_le_of_le_c738a7360b98
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:18:04.509739+00:00
-- url     : https://prove2.me/theorems/defb78b3-0507-5ea2-a476-a5eb4b6671fc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change integral le of le c738a7360b98: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change integral le of le c738a7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change integral le of le c738a7360b98 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Measure Change integral le of le c738a7360b98 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockMeasureChange.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockMeasureChange.lean#L30-L35

import Mathlib
import Definitions.hex_e4.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockMeasureChange
import Definitions.hex_80.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundBlock
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_37.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockMeasureChange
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory Matrix
  SupBoundCount
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockMeasureChange
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_integral_le_of_le_c738a7360b98 {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {g : X → ℝ}
    {c : ℝ} (hg0 : ∀ x, 0 ≤ g x) (hgc : ∀ x, g x ≤ c) : ∫ x, g x ∂μ ≤ c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockMeasureChange».«integral_le_of_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockMeasureChange_integral_le_of_le_c738a7360b98
