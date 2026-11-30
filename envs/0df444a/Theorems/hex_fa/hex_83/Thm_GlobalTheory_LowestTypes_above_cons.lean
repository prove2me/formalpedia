-- Prove2me | Theorems.hex_fa.hex_83.Thm_GlobalTheory_LowestTypes_above_cons
-- name    : GlobalTheory.LowestTypes.above_cons
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:49:42.74899+00:00
-- url     : https://prove2.me/theorems/fa835e90-3358-4285-9430-913aab5e9f72
-- title:
--   Lowest Types: above cons
-- statement:
--   The Lowest Types construction uses the above cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L15-L16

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

theorem GlobalTheory.LowestTypes.above_cons (e : ℚ) (l : List ℚ) (v : ℚ) :
    above (e :: l) v = (if v < e then 1 else 0) + above l v := by sorry
