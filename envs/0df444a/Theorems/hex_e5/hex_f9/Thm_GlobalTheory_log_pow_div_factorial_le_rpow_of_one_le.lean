-- Prove2me | Theorems.hex_e5.hex_f9.Thm_GlobalTheory_log_pow_div_factorial_le_rpow_of_one_le
-- name    : GlobalTheory.log_pow_div_factorial_le_rpow_of_one_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:07:55.715311+00:00
-- url     : https://prove2.me/theorems/e5f9f6ad-0c2f-5fe8-9e46-fcb51a8ad709
-- title:
--   Global Theory: log pow div factorial le rpow of one le
-- statement:
--   The Global Theory construction uses the log pow div factorial le rpow of one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassNumberMulRegulatorLeSqrtDiscrRpow.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassNumberMulRegulatorLeSqrtDiscrRpow.lean#L9-L15

import Mathlib
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_88.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegulatorLeSumSmallIdealsInClassStatement
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumAbsNormRpowNegLeDedekindZetaBoundStatement
import Definitions.hex_00.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberMulRegulatorLeSqrtDiscrRpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Finset
open GlobalTheory

theorem GlobalTheory.log_pow_div_factorial_le_rpow_of_one_le {u s : ℝ} (hu : 1 ≤ u) (hs : 1 ≤ s) (r : ℕ) :
    Real.log u ^ r / (r.factorial : ℝ) ≤ u ^ s := by sorry
