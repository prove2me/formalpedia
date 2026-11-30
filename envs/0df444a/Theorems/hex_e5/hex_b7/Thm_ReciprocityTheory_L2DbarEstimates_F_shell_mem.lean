-- Prove2me | Theorems.hex_e5.hex_b7.Thm_ReciprocityTheory_L2DbarEstimates_F_shell_mem
-- name    : ReciprocityTheory.L2DbarEstimates.F.shell_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:04:11.810215+00:00
-- url     : https://prove2.me/theorems/e5b746fa-494d-5f13-b387-e89b917a2fb7
-- title:
--   F: shell mem
-- statement:
--   The F construction uses the shell mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/Localization/ShellCeilEq.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/Localization/ShellCeilEq.lean#L11-L21

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_73.hex_75.Def_ReciprocityTheory_L2DbarEstimates_Localization_ShellCeilEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.F.shell_mem (a t : ℝ) (ht : a + 1 < t) :
    a + 1 + (⌈t - a - 2⌉₊ : ℝ) < t ∧ t ≤ a + 2 + (⌈t - a - 2⌉₊ : ℝ) := by sorry
