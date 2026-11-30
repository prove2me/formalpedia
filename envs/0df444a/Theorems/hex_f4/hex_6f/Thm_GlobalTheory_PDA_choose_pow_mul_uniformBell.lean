-- Prove2me | Theorems.hex_f4.hex_6f.Thm_GlobalTheory_PDA_choose_pow_mul_uniformBell
-- name    : GlobalTheory.PDA.choose_pow_mul_uniformBell
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:10:28.724514+00:00
-- url     : https://prove2.me/theorems/f46fe714-9a2c-5ed2-a854-40088d050eca
-- title:
--   PDA: choose pow mul uniform Bell
-- statement:
--   The PDA construction uses the choose pow mul uniform Bell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L105-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L105-L118

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset

theorem GlobalTheory.PDA.choose_pow_mul_uniformBell (m K n : ℕ) (hm : m ≠ 0) (hK : K ≠ 0) :
    (m + K).choose m ^ n * n.uniformBell (m + K) =
      n.factorial * n.uniformBell m * n.uniformBell K * (n * m + n * K).choose (n * m) := by sorry
