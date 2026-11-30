-- Prove2me | Theorems.hex_fa.hex_c5.Thm_GlobalTheory_Cris_ExpBij_mem_dpFil_one
-- name    : GlobalTheory.Cris.ExpBij.mem_dpFil_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:39:09.67814+00:00
-- url     : https://prove2.me/theorems/fac5c882-663f-5596-ac06-123d63f43418
-- title:
--   Exp Bij: mem dp Fil one
-- statement:
--   The Exp Bij construction uses the mem dp Fil one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerFiltration.lean#L130-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerFiltration.lean#L130-L132

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ExpBij
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)
set_option autoImplicit false
open DividedPowers
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)

theorem GlobalTheory.Cris.ExpBij.mem_dpFil_one {a : B} (ha : a ∈ J) : a ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ 1 := by sorry
