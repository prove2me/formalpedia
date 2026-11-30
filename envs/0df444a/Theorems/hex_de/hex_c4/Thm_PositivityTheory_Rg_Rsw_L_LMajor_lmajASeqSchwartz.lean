-- Prove2me | Theorems.hex_de.hex_c4.Thm_PositivityTheory_Rg_Rsw_L_LMajor_lmajASeqSchwartz
-- name    : PositivityTheory.Rg.Rsw.L.LMajor.lmajASeqSchwartz
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:42:43.789318+00:00
-- url     : https://prove2.me/theorems/dec4b534-06e4-4e12-bb15-b6dca6640cba
-- title:
--   LMajor: lmaj ASeq Schwartz
-- statement:
--   The LMajor construction uses the lmaj ASeq Schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LmajABumpDerivZero.lean#L22-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LmajABumpDerivZero.lean#L22-L100

import Mathlib
import Definitions.hex_35.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LmajABumpDerivZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LMajor
open Metric
open scoped ContDiff

theorem PositivityTheory.Rg.Rsw.L.LMajor.lmajASeqSchwartz (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n)
    (hb : ∀ k : ℕ, Summable (fun n : ℕ => b n * ((n : ℝ) + 2) ^ k)) :
    ∃ h : SchwartzMap ℝ ℂ, (∀ t, 0 ≤ (h t).re ∧ (h t).im = 0) ∧
      ∀ (n : ℕ) (t : ℝ), |t - n| ≤ 1 → b n ≤ (h t).re := by sorry
