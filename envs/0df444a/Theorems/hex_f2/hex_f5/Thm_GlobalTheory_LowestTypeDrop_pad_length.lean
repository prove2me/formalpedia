-- Prove2me | Theorems.hex_f2.hex_f5.Thm_GlobalTheory_LowestTypeDrop_pad_length
-- name    : GlobalTheory.LowestTypeDrop.pad_length
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:43:04.812269+00:00
-- url     : https://prove2.me/theorems/f2f5a22f-e12e-5241-abfd-88710a796eb7
-- title:
--   Lowest Type Drop: pad length
-- statement:
--   The Lowest Type Drop construction uses the pad length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L145-L147

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypeDrop

theorem GlobalTheory.LowestTypeDrop.pad_length (a b : List ℤ) (n : ℕ) (h : a.length + b.length ≤ n) :
    (pad a (n - a.length - b.length) b).length = n := by sorry
