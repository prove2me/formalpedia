-- Prove2me | Theorems.hex_e8.hex_4a.Thm_GlobalTheory_CompanionTheory_OdeRoots_Above_odeB
-- name    : GlobalTheory.CompanionTheory.OdeRoots.Above.odeB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:56:53.040356+00:00
-- url     : https://prove2.me/theorems/e84a276d-cc53-504a-b4ca-7a37a717b6b3
-- title:
--   Above: ode B
-- statement:
--   The Above construction uses the ode B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentOdeSecond.lean#L119-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentOdeSecond.lean#L119-L315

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

theorem GlobalTheory.CompanionTheory.OdeRoots.Above.odeB : CompanionTheory.RgExh.Dec.N.OdeB := by sorry
