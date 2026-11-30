-- Prove2me | Theorems.hex_dc.hex_5e.Thm_GlobalTheory_SplitDP_th_zero
-- name    : GlobalTheory.SplitDP.th_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:07:34.630519+00:00
-- url     : https://prove2.me/theorems/dc5e9d08-4d17-5b1c-ab44-d3432fe3a1dc
-- title:
--   Split DP: th zero
-- statement:
--   The Split DP construction uses the th zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersSplitAugmentationExtension.lean#L125-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersSplitAugmentationExtension.lean#L125-L128

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitDP
open Finset
variable {B : Type} [CommRing B] {J : Ideal B} {P : Type} [CommRing P] [Algebra B P]
  {𝔞 : Ideal P}
variable {δ : DividedPowers J} {ε : P →ₐ[B] B} {η : DividedPowers 𝔞}

theorem GlobalTheory.SplitDP.th_zero (h𝔞 : ∀ p, p ∈ 𝔞 ↔ ε p = 0) (x : P) (hx : x ∈ J.map (algebraMap B P) ⊔ 𝔞) :
    th δ ε η 0 x = 1 := by sorry
