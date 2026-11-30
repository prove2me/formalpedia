-- Prove2me | Theorems.hex_e1.hex_9d.Thm_GlobalTheory_HCEntries_one_le_k
-- name    : GlobalTheory.HCEntries.one_le_k
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:21:30.826668+00:00
-- url     : https://prove2.me/theorems/e19d74b5-8c50-5764-a6b3-5bc27d5a64ae
-- title:
--   HCEntries: one le k
-- statement:
--   The HCEntries construction uses the one le k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OneLeLetterBlockLength.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OneLeLetterBlockLength.lean#L26-L28

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.HCEntries
variable {D : D7} {L : SizeData₂ D}

theorem GlobalTheory.HCEntries.one_le_k (D : D7) : (1 : ℝ) ≤ D.R.k := by sorry
