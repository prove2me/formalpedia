-- Prove2me | Theorems.hex_ec.hex_90.Thm_GlobalTheory_CompanionTheory_OdeRoots_Above_energy_lower
-- name    : GlobalTheory.CompanionTheory.OdeRoots.Above.energy_lower
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:56:42.021148+00:00
-- url     : https://prove2.me/theorems/ec905079-3876-5cda-879e-2855f8e237d9
-- title:
--   Above: energy lower
-- statement:
--   The Above construction uses the energy lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentOdeSecond.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentOdeSecond.lean#L11-L32

import Mathlib
import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_e3.hex_36.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentOdeSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OdeRoots GlobalTheory.CompanionTheory.OdeRoots.Above

theorem GlobalTheory.CompanionTheory.OdeRoots.Above.energy_lower (z x y : ℂ) (s d e : ℝ) (hd : 0 < d) (he : 0 ≤ e) :
    (2 * (z.re - s) - d) * (‖x‖ ^ 2 * e) - (1 / d) * (‖y‖ ^ 2 * e) ≤
      2 * (inner ℝ x (z * x + y)) * e + ‖x‖ ^ 2 * (e * (-2 * s)) := by sorry
