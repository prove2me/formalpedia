-- Prove2me | Theorems.hex_fd.hex_5f.Thm_GlobalTheory_T_sum_point_of_size
-- name    : GlobalTheory.T.sum_point_of_size
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:12:48.082481+00:00
-- url     : https://prove2.me/theorems/fd5fdbe8-4578-5be5-8f7e-c8bb41044274
-- title:
--   T: sum point of size
-- statement:
--   The T construction uses the sum point of size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPointOfSizeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPointOfSizeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPointOfSize
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_8e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPointOfSizeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RefSum GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_point_of_size : Size → SumPt := by sorry
