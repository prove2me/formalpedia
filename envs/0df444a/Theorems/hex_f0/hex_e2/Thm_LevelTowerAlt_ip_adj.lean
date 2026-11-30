-- Prove2me | Theorems.hex_f0.hex_e2.Thm_LevelTowerAlt_ip_adj
-- name    : LevelTowerAlt.ip_adj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:55:06.480132+00:00
-- url     : https://prove2.me/theorems/f0e201a4-c7e8-5b0d-afd6-b39c8e0dd4b5
-- title:
--   Level Tower Alt: ip adj
-- statement:
--   The Level Tower Alt construction uses the ip adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L368-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L368-L390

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)

theorem LevelTowerAlt.ip_adj (a : 𝓞 E) (x y : Fin g → ℂ) :
    R.ip y (R.B a x) = R.ip (R.B (IsCMField.ringOfIntegersComplexConj E a) y) x := by sorry
