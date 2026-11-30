-- Prove2me | Theorems.hex_e7.hex_fd.Thm_GlobalTheory_MomOne_ShiftComp_shift_mulS
-- name    : GlobalTheory.MomOne.ShiftComp.shift_mulS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:54:04.224274+00:00
-- url     : https://prove2.me/theorems/e7fde9a9-be4d-5b53-bd03-89e79e9d2e26
-- title:
--   Shift Comp: shift mul S
-- statement:
--   The Shift Comp construction uses the shift mul S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesMultiplicativeShiftCompAndSubst.lean#L256-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesMultiplicativeShiftCompAndSubst.lean#L256-L271

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_a0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ShiftComp
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.ShiftComp.shift_mulS {ζ : ℂ_[q]} {n k : ℕ} {a : ℤ_[q]} (h : ζ ^ (q ^ n) = 1)
    (ha : ‖a - (k : ℤ_[q])‖ ≤ (q : ℝ) ^ (-(n : ℤ))) :
    shiftS ζ (mulS a) = C (ζ ^ k) * (1 + mulS a) - 1 := by sorry
