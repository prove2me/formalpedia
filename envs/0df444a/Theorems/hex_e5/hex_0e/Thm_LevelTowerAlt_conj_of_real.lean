-- Prove2me | Theorems.hex_e5.hex_0e.Thm_LevelTowerAlt_conj_of_real
-- name    : LevelTowerAlt.conj_of_real
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:32.437362+00:00
-- url     : https://prove2.me/theorems/e50ed8dc-701f-402c-89d6-370145eccde8
-- title:
--   Level Tower Alt: conj of real
-- statement:
--   The Level Tower Alt construction uses the conj of real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L82-L92

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E]
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem LevelTowerAlt.conj_of_real {h : (𝓞 E →+* ℂ) → ℂ} (hr : ∀ a, (∑ s : 𝓞 E →+* ℂ, s a * h s).im = 0)
    (s : 𝓞 E →+* ℂ) : h ((starRingEnd ℂ).comp s) = conj (h s) := by sorry
