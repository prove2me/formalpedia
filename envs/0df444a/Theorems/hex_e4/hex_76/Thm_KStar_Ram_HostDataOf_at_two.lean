-- Prove2me | Theorems.hex_e4.hex_76.Thm_KStar_Ram_HostDataOf_at_two
-- name    : KStar.Ram.HostDataOf.at_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:56:24.928938+00:00
-- url     : https://prove2.me/theorems/e47617eb-2ac5-5a0a-8428-26962e753f98
-- title:
--   Host Data Of: at two
-- statement:
--   The Host Data Of construction uses the at two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/HvQuadInertia.lean#L120-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/HvQuadInertia.lean#L120-L183

import Definitions.hex_ba.hex_b7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ConductorDvdFieldConductorOfMem
import Definitions.hex_94.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Places
import Mathlib
import Definitions.hex_05.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ResDeg
import Definitions.hex_86.hex_95.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Bounds
import Definitions.hex_22.hex_40.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_HvQuadInertia
import Theorems.hex_4e.hex_d8.Thm_KStar_Ram_HostDataOf_card
import Theorems.hex_72.hex_a6.Thm_KStar_Ram_HostData_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] {n d q₁ : ℕ} {ch ps : DirichletCharacter ℂ N}
  {Y : Subgroup (DirichletCharacter ℂ N)}

theorem KStar.Ram.HostDataOf.at_two (h : HostDataOf n d q₁ ch ps Y) :
    n ∣ ramIdx 2 (hostCharsOf n ch ps Y) ∧ 2 ∣ ramIdx 2 (hostCharsOf n ch ps Y) ∧
      inertiaUnits N 2 ⊔ charKer (hostCharsOf n ch ps Y) =
        charKer (Subgroup.closure {ch, ps} ⊔
          (realCycSup n Y ⊓ condDvd N (ordCompl[2] (fieldCond Y)))) ∧
      ramIdx 2 (hostCharsOf n ch ps Y) *
          Nat.card ↥(realCycSup n Y ⊓ condDvd N (ordCompl[2] (fieldCond Y))) =
        Nat.card (realCycSup n Y) ∧
      resDeg 2 (hostCharsOf n ch ps Y) = Nat.lcm 2 (resDeg 2 (realCycSup n Y)) ∧
      (¬ 2 ∣ fieldCond Y →
        ramIdx 2 (hostCharsOf n ch ps Y) = n ∧
        resDeg 2 (hostCharsOf n ch ps Y) = Nat.lcm 2 (resDeg 2 Y) ∧
        numPlaces 2 (hostCharsOf n ch ps Y) * Nat.lcm 2 (resDeg 2 Y) = 4 * Nat.card Y ∧
        numPlaces 2 (evenPart (hostCharsOf n ch ps Y)) * Nat.lcm 2 (resDeg 2 Y) =
          2 * Nat.card Y) := by sorry
