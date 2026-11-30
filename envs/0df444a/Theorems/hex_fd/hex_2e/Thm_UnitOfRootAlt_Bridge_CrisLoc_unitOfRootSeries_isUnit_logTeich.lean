-- Prove2me | Theorems.hex_fd.hex_2e.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_isUnit_logTeich
-- name    : UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries.isUnit_logTeich
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:06:35.636721+00:00
-- url     : https://prove2.me/theorems/fd2e775c-f3ae-41c2-8a1c-1e502d439d5f
-- title:
--   unit Of Root Series: is Unit log Teich
-- statement:
--   The unit Of Root Series construction uses the is Unit log Teich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/ExistsPowDivFactorial.lean#L925-L934
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/ExistsPowDivFactorial.lean#L925-L934

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Theorems.hex_14.hex_a1.Thm_Reformulated_AutPerF_Bcris_isUnit_logTeich

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UnitOfRootAlt
noncomputable section
open Ideal Reformulated.AutPerF
open scoped Nat
open UnitOfRootAlt.Bridge UnitOfRootAlt.Bridge.CrisLoc UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries
variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

theorem UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries.isUnit_logTeich [IsDomain R] [ValuationRing R] [IsAlgClosed (FractionRing R)] [CharZero R]
    (η : tateModule p R) (h : η ≠ 1) : IsUnit (Bcris.logTeich η) := by sorry
