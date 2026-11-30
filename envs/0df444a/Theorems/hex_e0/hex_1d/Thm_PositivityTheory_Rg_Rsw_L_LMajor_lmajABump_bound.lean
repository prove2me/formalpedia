-- Prove2me | Theorems.hex_e0.hex_1d.Thm_PositivityTheory_Rg_Rsw_L_LMajor_lmajABump_bound
-- name    : PositivityTheory.Rg.Rsw.L.LMajor.lmajABump_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:42:49.858635+00:00
-- url     : https://prove2.me/theorems/e01d0ebb-f97b-4f81-b8c1-a717766bfcce
-- title:
--   LMajor: lmaj ABump bound
-- statement:
--   The LMajor construction uses the lmaj ABump bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LmajABumpDerivZero.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LmajABumpDerivZero.lean#L12-L14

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

theorem PositivityTheory.Rg.Rsw.L.LMajor.lmajABump_bound (m : ℕ) : ∃ C, ∀ t : ℝ, ‖iteratedFDeriv ℝ m lmajABump t‖ ≤ C := by sorry
