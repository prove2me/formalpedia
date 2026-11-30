-- Prove2me | Theorems.hex_e7.hex_f2.Thm_GlobalTheory_Cris_ExpBij_dpFil_anti
-- name    : GlobalTheory.Cris.ExpBij.dpFil_anti
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:01:02.345991+00:00
-- url     : https://prove2.me/theorems/e7f2e7ff-0cdd-43e9-993c-5a8db1a07a1c
-- title:
--   Exp Bij: dp Fil anti
-- statement:
--   The Exp Bij construction uses the dp Fil anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerFiltration.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerFiltration.lean#L24-L28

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

theorem GlobalTheory.Cris.ExpBij.dpFil_anti {m n : ℕ} (h : m ≤ n) :
    _root_.GlobalTheory.Cris.ExpBij.dpFil δ n ≤ _root_.GlobalTheory.Cris.ExpBij.dpFil δ m := by sorry
