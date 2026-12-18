-- Prove2me | Theorems.hex_e7.hex_98.Thm_GlobalTheory_T_sum_point_of_weight_numerical
-- name    : GlobalTheory.T.sum_point_of_weight_numerical
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:55:03.314463+00:00
-- url     : https://prove2.me/theorems/e798a8c6-b388-5705-9581-dcdf6a28fa15
-- title:
--   T: sum point of weight numerical
-- statement:
--   The T construction uses the sum point of weight numerical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPointOfWeightNumericalStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPointOfWeightNumericalStatement.lean#L6-L7

import Mathlib
import Definitions.hex_58.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPointOfWeightNumerical
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPointOfWeightNumericalStatement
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

theorem GlobalTheory.T.sum_point_of_weight_numerical : WtPt → NumPt → SumPt := by sorry
