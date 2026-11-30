-- Prove2me | Theorems.hex_f8.hex_08.Thm_P2M_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_logTeich_padicPow__92f1e2da8a9e
-- name    : P2M_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_logTeich_padicPow__92f1e2da8a9e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:33:50.775001+00:00
-- url     : https://prove2.me/theorems/f808b607-c819-5eea-9b0e-a675912888bc
-- title:
--   P2 M Cris Extension Bridge Cris Loc Cris Extension Lemmas log Teich padic Pow  92f1e2da8a9e: P2 M Cris Extension Bridge Cris Loc Cris Extension Lemmas log Teich padic Pow  92f1e2da8a9e
-- statement:
--   The P2 M Cris Extension Bridge Cris Loc Cris Extension Lemmas log Teich padic Pow  92f1e2da8a9e construction uses the P2 M Cris Extension Bridge Cris Loc Cris Extension Lemmas log Teich padic Pow  92f1e2da8a9e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/ExistsPowDivFactorial.lean#L1200-L1210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/ExistsPowDivFactorial.lean#L1200-L1210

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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrisExtension
noncomputable section
open Ideal Reformulated.AutPerF
open scoped Nat
open CrisExtension.Bridge CrisExtension.Bridge.CrisLoc CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

theorem P2M_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_logTeich_padicPow__92f1e2da8a9e (η : tateModule p R) (a : ℤ_[p]) :
    Acris.logTeich η ∣ Acris.logTeich (tateModule.padicPow η a) := by sorry

alias «CrisExtension».«Bridge».«CrisLoc».«CrisExtensionLemmas».«logTeich_padicPow'» := P2M_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_logTeich_padicPow__92f1e2da8a9e
