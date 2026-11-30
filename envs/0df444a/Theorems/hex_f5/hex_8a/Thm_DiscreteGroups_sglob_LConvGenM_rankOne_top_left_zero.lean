-- Prove2me | Theorems.hex_f5.hex_8a.Thm_DiscreteGroups_sglob_LConvGenM_rankOne_top_left_zero
-- name    : DiscreteGroups.sglob.LConvGenM.rankOne_top_left_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:05:11.562307+00:00
-- url     : https://prove2.me/theorems/f58ad4a6-fc66-5b8c-9d02-dd0cc8ed3a78
-- title:
--   LConv Gen M: rank One top left zero
-- statement:
--   The LConv Gen M construction uses the rank One top left zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RankOneTopLeftZero.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RankOneTopLeftZero.lean#L73-L79

import Definitions.hex_de.hex_32.Def_Development_DiscreteGroups_GlobalIrreducibility_EntriesOfMemUnipRad
import Definitions.hex_2b.hex_93.Def_Development_DiscreteGroups_GlobalIrreducibility_RankOneTopLeftZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}
variable (j : ℕ) (hj : j < n) (hj1 : 1 ≤ j) (ξ : Fin n → k)

theorem DiscreteGroups.sglob.LConvGenM.rankOne_top_left_zero : ∀ i l : Fin n, (j ≤ i.val ∨ j ≤ l.val) → R1 j hj hj1 ξ i l = 0 := by sorry
