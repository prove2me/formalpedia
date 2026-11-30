-- Prove2me | Theorems.hex_f5.hex_d2.Thm_GlobalTheory_LKTrip_uSimR_ubc
-- name    : GlobalTheory.LKTrip.uSimR_ubc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:05:53.20255+00:00
-- url     : https://prove2.me/theorems/f5d2fe1b-e365-55e1-bd0d-c881fe78c52b
-- title:
--   LKTrip: u Sim R ubc
-- statement:
--   The LKTrip construction uses the u Sim R ubc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L347-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L347-L348

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
variable {C : Type} [Ring C] [Algebra ℚ C] (star : C →+* Cᵐᵒᵖ)
variable {star}

theorem GlobalTheory.LKTrip.uSimR_ubc (R : Type) [CommRing R] [Algebra ℚ R] (g : UQpts star) :
    ((uSimR R (ubc R g) : Rˣ) : R) = algebraMap ℚ R (uSimQ g : ℚ) := by sorry
