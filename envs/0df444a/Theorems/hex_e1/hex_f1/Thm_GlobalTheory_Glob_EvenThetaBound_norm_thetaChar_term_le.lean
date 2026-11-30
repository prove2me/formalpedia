-- Prove2me | Theorems.hex_e1.hex_f1.Thm_GlobalTheory_Glob_EvenThetaBound_norm_thetaChar_term_le
-- name    : GlobalTheory.Glob.EvenThetaBound.norm_thetaChar_term_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:48:27.173803+00:00
-- url     : https://prove2.me/theorems/e1f1b123-87d0-573f-9c6b-52f56ae99d88
-- title:
--   Even Theta Bound: norm theta Char term le
-- statement:
--   The Even Theta Bound construction uses the norm theta Char term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormThetaCharTermLe.lean#L9-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormThetaCharTermLe.lean#L9-L32

import Mathlib
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JacobiThetaHalfCharacteristic
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormThetaCharTermLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.EvenThetaBound
open Complex

theorem GlobalTheory.Glob.EvenThetaBound.norm_thetaChar_term_le (a b : Fin 2) (τ : ℂ) (hτ : 1 / 2 ≤ τ.im) (n : ℤ) :
    ‖cexp ((Real.pi : ℂ) * I * ((n : ℂ) + ((a : ℕ) : ℂ) / 2) ^ 2 * τ +
      2 * (Real.pi : ℂ) * I * ((n : ℂ) + ((a : ℕ) : ℂ) / 2) * (0 + ((b : ℕ) : ℂ) / 2))‖ ≤
      Real.exp (-Real.pi * (1 / 2 * (n : ℝ) ^ 2 - 2 * 1 * |(n : ℝ)|)) := by sorry
