-- Prove2me | Theorems.hex_e7.hex_48.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuotientEigenDifference_resPair_perfect
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.resPair_perfect
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:37:20.938674+00:00
-- url     : https://prove2.me/theorems/e748b528-168f-4c92-a593-b2727bd62de3
-- title:
--   Quotient Eigen Difference: res Pair perfect
-- statement:
--   The Quotient Eigen Difference construction uses the res Pair perfect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L254-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/QuotientEigenDifference.lean#L254-L290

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.resPair_perfect (a : Bool → w.valuationSubring) (h : a true ≠ a false) (r : ℕ)
    (x : Bool → Fin r → C) :
    x ∈ freeLattice a r ↔ ∀ y ∈ freeLattice a r, resPair a r x y ∈ w.valuationSubring := by sorry
