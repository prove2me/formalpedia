-- Prove2me | Theorems.hex_e6.hex_01.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_perm_79b4c619b1db
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_perm_79b4c619b1db
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:33:12.689722+00:00
-- url     : https://prove2.me/theorems/e6016d5f-7dce-5b3a-9890-6d97dfc5e097
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy perm 79b4c619b1db: P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy perm 79b4c619b1db
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy perm 79b4c619b1db construction uses the P2 M Ground Theory Heights  Heights Chart Energy Diagonal Alt diag Energy perm 79b4c619b1db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L71-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergyDiagonal.lean#L71-L96

import Mathlib
import Definitions.hex_6d.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyDiagonal
import Definitions.hex_cb.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyInvariant
import Definitions.hex_94.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyCocycle
import Definitions.hex_c9.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergyDiagonal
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
open ReciprocityTheory.ChartRestriction.G.Geo Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.ChartEnergyDiagonalAlt

theorem P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_perm_79b4c619b1db (hI : ChartEnergyLinearInvariant.Statement) {e : ℕ} {l : Fin (e + 1) → ℝ}
    (hl : ∀ j, 0 < l j) (σ : Equiv.Perm (Fin (e + 1))) : diagEnergy (l ∘ σ) = diagEnergy l := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergyDiagonalAlt».«diagEnergy_perm» := P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_perm_79b4c619b1db
