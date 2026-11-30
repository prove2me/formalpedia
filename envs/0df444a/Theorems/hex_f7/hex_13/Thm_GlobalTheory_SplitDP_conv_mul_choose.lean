-- Prove2me | Theorems.hex_f7.hex_13.Thm_GlobalTheory_SplitDP_conv_mul_choose
-- name    : GlobalTheory.SplitDP.conv_mul_choose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:07:22.353354+00:00
-- url     : https://prove2.me/theorems/f713f5d8-b413-5210-8311-9fdf7a45f4a9
-- title:
--   Split DP: conv mul choose
-- statement:
--   The Split DP construction uses the conv mul choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersSplitAugmentationExtension.lean#L14-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersSplitAugmentationExtension.lean#L14-L67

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

theorem GlobalTheory.SplitDP.conv_mul_choose {R : Type} [CommRing R] (f g : ℕ → R)
    (hf : ∀ a c, f a * f c = ((a + c).choose a : R) * f (a + c))
    (hg : ∀ b d, g b * g d = ((b + d).choose b : R) * g (b + d)) (m n : ℕ) :
    (∑ p ∈ antidiagonal m, f p.1 * g p.2) * (∑ q ∈ antidiagonal n, f q.1 * g q.2) =
      ((m + n).choose m : R) * ∑ r ∈ antidiagonal (m + n), f r.1 * g r.2 := by sorry
