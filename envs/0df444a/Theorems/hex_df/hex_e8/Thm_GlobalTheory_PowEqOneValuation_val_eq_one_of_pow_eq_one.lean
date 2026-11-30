-- Prove2me | Theorems.hex_df.hex_e8.Thm_GlobalTheory_PowEqOneValuation_val_eq_one_of_pow_eq_one
-- name    : GlobalTheory.PowEqOneValuation.val_eq_one_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:55:45.239805+00:00
-- url     : https://prove2.me/theorems/dfe841a2-a074-4a91-bdcf-af86fff9d39f
-- title:
--   Pow Eq One Valuation: val eq one of pow eq one
-- statement:
--   The Pow Eq One Valuation construction uses the val eq one of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPowEqOneOfValuationSubLtOne.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfPowEqOneOfValuationSubLtOne.lean#L7-L10

import Mathlib
import Definitions.hex_bb.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfPowEqOneOfValuationSubLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1
open GlobalTheory GlobalTheory.PowEqOneValuation

theorem GlobalTheory.PowEqOneValuation.val_eq_one_of_pow_eq_one {Ω Γ : Type*} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation Ω Γ) {m : ℕ} (hm : m ≠ 0) {x : Ω} (hx : x ^ m = 1) : v x = 1 := by sorry
