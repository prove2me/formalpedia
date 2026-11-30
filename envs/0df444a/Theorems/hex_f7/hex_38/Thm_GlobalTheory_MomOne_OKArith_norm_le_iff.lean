-- Prove2me | Theorems.hex_f7.hex_38.Thm_GlobalTheory_MomOne_OKArith_norm_le_iff
-- name    : GlobalTheory.MomOne.OKArith.norm_le_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:45:49.438404+00:00
-- url     : https://prove2.me/theorems/f7381105-b369-49ae-b686-ec4d86c6e06e
-- title:
--   OKArith: norm le iff
-- statement:
--   The OKArith construction uses the norm le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ImagQuadraticMaximalOrderArithmeticAtSplitPrime.lean#L164-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ImagQuadraticMaximalOrderArithmeticAtSplitPrime.lean#L164-L166

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.OKArith
variable {q : ℕ} [hq : Fact q.Prime]

theorem GlobalTheory.MomOne.OKArith.norm_le_iff (a : ℤ_[q]) (n : ℕ) :
    ‖zcHom q a‖ ≤ (q : ℝ) ^ (-(n : ℤ)) ↔ (q : ℤ_[q]) ^ n ∣ a := by sorry
