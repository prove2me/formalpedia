-- Prove2me | Theorems.hex_e0.hex_9e.Thm_GlobalTheory_TaylorLevi_quad_re
-- name    : GlobalTheory.TaylorLevi.quad_re
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:56:47.029688+00:00
-- url     : https://prove2.me/theorems/e09e598f-8e70-5a02-9e23-715c1c309b09
-- title:
--   Taylor Levi: quad re
-- statement:
--   The Taylor Levi construction uses the quad re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHoloQuadraticAddLeviIsLittleO.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHoloQuadraticAddLeviIsLittleO.lean#L87-L96

import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_bd.hex_d9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_RegMaxA
import Definitions.hex_2e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHoloQuadraticAddLeviIsLittleO
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.TaylorLevi
variable {n : ℕ}
noncomputable section

theorem GlobalTheory.TaylorLevi.quad_re (B : V n →L[ℝ] V n →L[ℝ] ℝ) (ξ : Fin n → ℂ) :
    (∑ j, ∑ k, quadCoef B j k * ξ j * ξ k).re =
      B (rmVec ξ) (rmVec ξ) - B (Complex.I • rmVec ξ) (Complex.I • rmVec ξ) := by sorry
