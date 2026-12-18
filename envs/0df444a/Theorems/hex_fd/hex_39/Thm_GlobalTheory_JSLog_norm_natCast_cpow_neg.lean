-- Prove2me | Theorems.hex_fd.hex_39.Thm_GlobalTheory_JSLog_norm_natCast_cpow_neg
-- name    : GlobalTheory.JSLog.norm_natCast_cpow_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:31:59.180964+00:00
-- url     : https://prove2.me/theorems/fd396d55-9252-599a-9d24-d0a11e0b6a33
-- title:
--   JSLog: norm nat Cast cpow neg
-- statement:
--   The JSLog construction uses the norm nat Cast cpow neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalRankinSelbergLogarithmFormula.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalRankinSelbergLogarithmFormula.lean#L43-L44

import Mathlib
import Definitions.hex_41.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLocLConjBound
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConjStatement
import Definitions.hex_46.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergLogarithmFormula
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex ComplexConjugate NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSLog

theorem GlobalTheory.JSLog.norm_natCast_cpow_neg (q : ℕ) (hq : 0 < q) (s : ℂ) : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by sorry
