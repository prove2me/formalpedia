-- Prove2me | Theorems.hex_dd.hex_2b.Thm_GlobalTheory_UnitaryAvg_cc_mul
-- name    : GlobalTheory.UnitaryAvg.cc_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:05.784106+00:00
-- url     : https://prove2.me/theorems/dd2b4767-6118-5ebe-8637-272a8b02a723
-- title:
--   Unitary Avg: cc mul
-- statement:
--   The Unitary Avg construction uses the cc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAverageKillsFockComplementRelInvariants.lean#L140-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAverageKillsFockComplementRelInvariants.lean#L140-L150

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_67.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSFockColumnSubstitutionUnitaryStatement
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAverageKillsFockComplementRelInvariants
import Theorems.hex_90.hex_13.Thm_Formalism_Q3_cc_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.UnitaryAvg
open MvPolynomial GlobalTheory.MinorFrame
variable {ι : Type} [Fintype ι] {K : Type} [Group K] [MeasurableSpace K] {a d : ℕ}

theorem GlobalTheory.UnitaryAvg.cc_mul (n : ι → ℕ) (ρ : K →* (ι → Matrix.unitaryGroup (Fin a) ℂ)) (g0 g : K) :
    cc n ρ g = detChar n (Mg ρ g0) * cc n ρ (g0 * g) := by sorry
