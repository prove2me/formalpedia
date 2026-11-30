-- Prove2me | Theorems.hex_f2.hex_72.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_good_add
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.good_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:27:33.306208+00:00
-- url     : https://prove2.me/theorems/f2722b98-8107-5b5a-86b7-13c5d415ca78
-- title:
--   Conjugation On Units: good add
-- statement:
--   The Conjugation On Units construction uses the good add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L106-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L106-L122

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) {V : Type} [NormedAddCommGroup V]
variable {ρ} {𝒢 : Submodule ℂ (V → X)}

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.good_add {G1 G2 : V → X} (h1 : Good ρ 𝒢 G1) (h2 : Good ρ 𝒢 G2) : Good ρ 𝒢 (G1 + G2) := by sorry
