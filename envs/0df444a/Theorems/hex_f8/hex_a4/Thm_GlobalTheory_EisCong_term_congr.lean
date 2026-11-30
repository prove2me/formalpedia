-- Prove2me | Theorems.hex_f8.hex_a4.Thm_GlobalTheory_EisCong_term_congr
-- name    : GlobalTheory.EisCong.term_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:32.89737+00:00
-- url     : https://prove2.me/theorems/f8a46289-2b96-44a1-8f1f-9b7d7f9cd84a
-- title:
--   Eis Cong: term congr
-- statement:
--   The Eis Cong construction uses the term congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean#L258-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean#L258-L272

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
omit [Fact p.Prime]

theorem GlobalTheory.EisCong.term_congr (hp0 : (p : K) ≠ 0) {N : ℕ} (hN : 0 < N) (n k : ℕ) {A a : ℤ}
    (h : A ≡ N * a [ZMOD ((N * p ^ n : ℕ) : ℤ)]) :
    ∃ y : ℤ, (p : K) ^ (n * k) * ((A : K) / ((N * p ^ n : ℕ) : K)) ^ k = (a : K) ^ k + (p : K) ^ n * y := by sorry
