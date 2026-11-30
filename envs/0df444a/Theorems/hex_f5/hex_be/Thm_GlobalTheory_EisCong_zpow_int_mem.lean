-- Prove2me | Theorems.hex_f5.hex_be.Thm_GlobalTheory_EisCong_zpow_int_mem
-- name    : GlobalTheory.EisCong.zpow_int_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:55:41.78959+00:00
-- url     : https://prove2.me/theorems/f5be0b5a-40ee-4117-be4d-3e53ed87bf7e
-- title:
--   Eis Cong: zpow int mem
-- statement:
--   The Eis Cong construction uses the zpow int mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean#L48-L51

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisCong
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.EisCong.zpow_int_mem {c : ℤ} (h : ¬ (p : ℤ) ∣ c) (e : ℤ) : (c : K) ^ e ∈ pInt p K := by sorry
