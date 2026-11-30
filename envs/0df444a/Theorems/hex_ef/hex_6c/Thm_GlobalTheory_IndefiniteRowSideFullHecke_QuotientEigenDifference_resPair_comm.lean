-- Prove2me | Theorems.hex_ef.hex_6c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_resPair_comm
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.resPair_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:37:21.974786+00:00
-- url     : https://prove2.me/theorems/ef6c58e2-fc0a-44ec-8792-23388dc99979
-- title:
--   Quotient Eigen Difference: res Pair comm
-- statement:
--   The Quotient Eigen Difference construction uses the res Pair comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L249-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L249-L252

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference
noncomputable section
variable {C : Type} [Field C] {w : Valuation C ℝ≥0}

theorem GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.resPair_comm (a : Bool → w.valuationSubring) (r : ℕ) (x y : Bool → Fin r → C) :
    resPair a r x y = resPair a r y x := by sorry
