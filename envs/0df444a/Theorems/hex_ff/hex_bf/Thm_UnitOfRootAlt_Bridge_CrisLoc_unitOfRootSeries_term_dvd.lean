-- Prove2me | Theorems.hex_ff.hex_bf.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_term_dvd
-- name    : UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries.term_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:34:51.933278+00:00
-- url     : https://prove2.me/theorems/ffbff970-9a32-4c80-b3f8-181d8395ab2a
-- title:
--   unit Of Root Series: term dvd
-- statement:
--   The unit Of Root Series construction uses the term dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/ExistsPowDivFactorial.lean#L823-L845
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/ExistsPowDivFactorial.lean#L823-L845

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
open UnitOfRootAlt
noncomputable section
open Ideal Reformulated.AutPerF
open scoped Nat
open UnitOfRootAlt.Bridge UnitOfRootAlt.Bridge.CrisLoc UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries

theorem UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries.term_dvd {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] (f : ℤ_[p] →+* A)
    (hc : ∀ (m : ℕ) (y z : A), (p : A) ^ m * y = (p : A) ^ m * z → y = z)
    {x : A} (hx : (p : A) ∣ x ^ p) {k n : ℕ} (hk : p * (2 * n + 2) ≤ k) {a : A}
    (ha : ((k + 1 : ℕ) : A) * a = x ^ (k + 1)) : x * (p : A) ^ n ∣ a := by sorry
