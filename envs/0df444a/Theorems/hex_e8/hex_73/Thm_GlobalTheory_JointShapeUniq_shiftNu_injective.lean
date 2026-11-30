-- Prove2me | Theorems.hex_e8.hex_73.Thm_GlobalTheory_JointShapeUniq_shiftNu_injective
-- name    : GlobalTheory.JointShapeUniq.shiftNu_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:22:07.741299+00:00
-- url     : https://prove2.me/theorems/e8739eba-37d1-47a3-8c21-c049f9983ec4
-- title:
--   Joint Shape Uniq: shift Nu injective
-- statement:
--   The Joint Shape Uniq construction uses the shift Nu injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointShapeUniqueAndDegWEq.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointShapeUniqueAndDegWEq.lean#L54-L59

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeUniqueAndDegWEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.JointShapeUniq

theorem GlobalTheory.JointShapeUniq.shiftNu_injective {p q : ℕ} (c : ℚ) :
    Function.Injective (shiftNu (p := p) (q := q) c) := by sorry
