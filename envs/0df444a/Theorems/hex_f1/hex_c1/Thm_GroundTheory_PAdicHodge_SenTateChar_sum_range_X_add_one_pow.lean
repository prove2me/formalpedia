-- Prove2me | Theorems.hex_f1.hex_c1.Thm_GroundTheory_PAdicHodge_SenTateChar_sum_range_X_add_one_pow
-- name    : GroundTheory.PAdicHodge.SenTateChar.sum_range_X_add_one_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:20:48.942506+00:00
-- url     : https://prove2.me/theorems/f1c1f59c-3c68-5125-a80b-7786f7acbb6e
-- title:
--   Sen Tate Char: sum range X add one pow
-- statement:
--   The Sen Tate Char construction uses the sum range X add one pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharStep.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharStep.lean#L15-L29

import Mathlib
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel Polynomial Module

theorem GroundTheory.PAdicHodge.SenTateChar.sum_range_X_add_one_pow (n : ℕ) :
    ∑ j ∈ Finset.range n, ((X : ℤ[X]) + 1) ^ j =
      ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℤ[X]) * X ^ i := by sorry
