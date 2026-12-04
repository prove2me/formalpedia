-- Prove2me | Theorems.hex_dd.hex_53.Thm_GlobalTheory_JSW_LogPos_locL_conj_eq_exp
-- name    : GlobalTheory.JSW.LogPos.locL_conj_eq_exp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:48:09.990123+00:00
-- url     : https://prove2.me/theorems/dd53a02d-0f57-5af8-ab5c-9acb94e3c8ee
-- title:
--   Log Pos: loc L conj eq exp
-- statement:
--   The Log Pos construction uses the loc L conj eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaxLocLConjBound.lean#L65-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaxLocLConjBound.lean#L65-L96

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_41.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLocLConjBound
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.LogPos

theorem GlobalTheory.JSW.LogPos.locL_conj_eq_exp (q : ℕ) (B : Multiset ℂˣ) (M : ℝ) (hM : ∀ b ∈ B, ‖(b : ℂ)‖ ^ 2 ≤ M) (σ : ℝ)
    (hσ : M * (q : ℝ) ^ (-σ) < 1) :
    ∃ L : ℝ, HasSum (fun n : ℕ => ((q : ℝ) ^ (-σ)) ^ n * normSq (B.map fun b : ℂˣ => (b : ℂ) ^ n).sum / n) L ∧
      locL q B (B.map star) σ = Real.exp L := by sorry
