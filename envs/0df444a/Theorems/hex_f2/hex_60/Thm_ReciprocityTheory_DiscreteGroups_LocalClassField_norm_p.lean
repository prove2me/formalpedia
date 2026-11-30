-- Prove2me | Theorems.hex_f2.hex_60.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_p
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.norm_p
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:01:45.302697+00:00
-- url     : https://prove2.me/theorems/f260448c-809c-42e4-ba6a-ea29e72623a6
-- title:
--   Local Class Field: norm p
-- statement:
--   The Local Class Field construction uses the norm p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ValUnitsB.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ValUnitsB.lean#L71-L73

import Definitions.hex_a4.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsA
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.norm_p : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by sorry
