-- Prove2me | Theorems.hex_fd.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vk_natCast_Ioi
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vk_natCast_Ioi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:43:40.775946+00:00
-- url     : https://prove2.me/theorems/fdc0b138-87c8-5336-9eb3-ef4e3073f688
-- title:
--   Lem K: vk nat Cast Ioi
-- statement:
--   The Lem K construction uses the vk nat Cast Ioi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaProductIdentity.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaProductIdentity.lean#L15-L19

import Definitions.hex_f4.hex_3f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VkGenSubStable
import Definitions.hex_16.hex_61.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaProductIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vk_natCast_Ioi (c : Fin n) : (((n - 1 - (c : ℕ) : ℕ) : ℝ) : ℂ) = ((n : ℂ) - 1 - (c : ℕ)) := by sorry
