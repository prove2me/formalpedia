-- Prove2me | Theorems.hex_ff.hex_21.Thm_P2M_GlobalTheory_CrisMaps__B_algebraMap_317f7131d843
-- name    : P2M_GlobalTheory_CrisMaps__B_algebraMap_317f7131d843
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:33:24.084876+00:00
-- url     : https://prove2.me/theorems/ff21cac4-544f-54df-ab7f-17fe15b4561f
-- title:
--   P2 M Global Theory Cris Maps  B algebra Map 317f7131d843: P2 M Global Theory Cris Maps  B algebra Map 317f7131d843
-- statement:
--   The P2 M Global Theory Cris Maps  B algebra Map 317f7131d843 construction uses the P2 M Global Theory Cris Maps  B algebra Map 317f7131d843 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMaps.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMaps.lean#L36-L38

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Theorems.hex_84.hex_53.Thm_P2M_FrobeniusPeriodAlgebraMap_Bridge_CrisMaps__B_algebraMap_faca082fbfc9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrisMaps
open Formalism
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_CrisMaps__B_algebraMap_317f7131d843 (l : ℕ) [Fact l.Prime] (x : Per.Acris l) :
    Per.φB l (algebraMap (Per.Acris l) (Per.Bcris l) x) = algebraMap (Per.Acris l) (Per.Bcris l) (frob l x) := by sorry

alias «GlobalTheory».«CrisMaps».«φB_algebraMap» := P2M_GlobalTheory_CrisMaps__B_algebraMap_317f7131d843
