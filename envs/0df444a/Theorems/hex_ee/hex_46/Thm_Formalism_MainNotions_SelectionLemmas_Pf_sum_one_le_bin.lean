-- Prove2me | Theorems.hex_ee.hex_46.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_one_le_bin
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_one_le_bin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:11:59.453984+00:00
-- url     : https://prove2.me/theorems/ee4684e7-b135-586b-9a05-c27a10740e0a
-- title:
--   Pf: sum one le bin
-- statement:
--   The Pf construction uses the sum one le bin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FamilyDegreesAdmissible.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FamilyDegreesAdmissible.lean#L11-L13

import Definitions.hex_ce.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FactorialMulChooseEqProdRange
import Definitions.hex_5a.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FamilyDegreesAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_one_le_bin (r K n : ℕ) : 1 ≤ sumBin r K n := by sorry
