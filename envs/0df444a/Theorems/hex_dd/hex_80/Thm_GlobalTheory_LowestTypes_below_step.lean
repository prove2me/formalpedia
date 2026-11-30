-- Prove2me | Theorems.hex_dd.hex_80.Thm_GlobalTheory_LowestTypes_below_step
-- name    : GlobalTheory.LowestTypes.below_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:40:24.93265+00:00
-- url     : https://prove2.me/theorems/dd80ff64-8d0a-58c0-8b24-66e32a44eec5
-- title:
--   Lowest Types: below step
-- statement:
--   The Lowest Types construction uses the below step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L73-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L73-L87

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypes

theorem GlobalTheory.LowestTypes.below_step {l : List ℚ} {u : ℚ} (h : ∀ e ∈ l, ∃ k : ℤ, e = u + k) :
    below l (u + 1) = below l u + l.count u := by sorry
