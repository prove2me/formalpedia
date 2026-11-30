-- Prove2me | Theorems.hex_e7.hex_dd.Thm_Formalism_MainNotions_TwistedPlaces_Sums_filter_sub_Icc
-- name    : Formalism.MainNotions.TwistedPlaces.Sums.filter_sub_Icc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:07:44.050342+00:00
-- url     : https://prove2.me/theorems/e7dd2383-d6f8-4b02-b04e-4890707b063a
-- title:
--   Sums: filter sub Icc
-- statement:
--   The Sums construction uses the filter sub Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L9-L14

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Sums
open Real Finset

theorem Formalism.MainNotions.TwistedPlaces.Sums.filter_sub_Icc (T : Finset ℕ) (Y : ℝ) :
    T.filter (fun l : ℕ => 1 ≤ l ∧ (l : ℝ) ≤ Y) ⊆ Finset.Icc 1 ⌊Y⌋₊ := by sorry
