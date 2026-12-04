-- Prove2me | Theorems.hex_f1.hex_83.Thm_GlobalTheory_KatzPull_lin_subst
-- name    : GlobalTheory.KatzPull.lin_subst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:34.385704+00:00
-- url     : https://prove2.me/theorems/f183fcfa-bc89-5ab1-92c1-9e009394fe0b
-- title:
--   Katz Pull: lin subst
-- statement:
--   The Katz Pull construction uses the lin subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmPullbackTeichmullerLift.lean#L25-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmPullbackTeichmullerLift.lean#L25-L58

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalTwoGroupsRulesStatement
import Definitions.hex_9a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubSubstIntegralOfIntegralDifferentialStatement
import Definitions.hex_c5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstMemIntegralDifferentialSubmoduleStatement
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesReductionModPrimeRulesStatement
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralReducingToMvPowerSeriesSubstStatement
import Definitions.hex_ab.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstLeadingOfAgreeDegreeOneStatement
import Definitions.hex_97.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPullbackTeichmullerLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.KatzPull
open GlobalTheory.Katz

theorem GlobalTheory.KatzPull.lin_subst {R : Type} [CommRing R] {d e : ℕ} (a : Fin e → MvPowerSeries (Fin d) R)
    (ha : ∀ j, constantCoeff (a j) = 0) (f : MvPowerSeries (Fin e) R) :
    lin (subst a f) = pullLin a (lin f) := by sorry
