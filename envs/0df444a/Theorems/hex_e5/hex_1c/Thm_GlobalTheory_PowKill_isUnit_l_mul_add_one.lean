-- Prove2me | Theorems.hex_e5.hex_1c.Thm_GlobalTheory_PowKill_isUnit_l_mul_add_one
-- name    : GlobalTheory.PowKill.isUnit_l_mul_add_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:32:13.086023+00:00
-- url     : https://prove2.me/theorems/e51c7ebd-3225-5023-82b8-72d298213d46
-- title:
--   Pow Kill: is Unit l mul add one
-- statement:
--   The Pow Kill construction uses the is Unit l mul add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowKillsFiniteLengthIntegralPowerSeri.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowKillsFiniteLengthIntegralPowerSeri.lean#L31-L45

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_09.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowKillsFiniteLengthIntegralPowerSeri
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.PowKill
variable {O : Type} [CommRing O] (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.PowKill.isUnit_l_mul_add_one (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K]
    [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (c : O) : IsUnit ((l : O) * c + 1) := by sorry
