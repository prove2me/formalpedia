-- Prove2me | Theorems.hex_dd.hex_2d.Thm_Submission_rollUpN_profile_gap
-- name    : Submission.rollUpN_profile_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:35:48.590385+00:00
-- url     : https://prove2.me/theorems/dd2ded0c-fc22-4d53-831d-28bfb32fc750
-- title:
--   Submission: roll Up N profile gap
-- statement:
--   The Submission construction uses the roll Up N profile gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/Solution.lean#L133-L141
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/Solution.lean#L133-L141

module
public import Definitions.hex_2f.hex_e3.Def_RamanujanNested
public import Definitions.hex_86.hex_ae.Def_RamanujanNested_Solution
public import Theorems.hex_09.hex_28.Thm_RamanujanNested_rollUpN_profile_gap

set_option autoImplicit true
@[expose] public section

theorem Submission.rollUpN_profile_gap {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (a R : ℕ → ℝ)
    (hR : ∀ k, 1 ≤ R (k + 1))
    (ha : ∀ k, R (k + 1) ^ n = 1 + a (k + 1) * R (k + 2)) :
    0 ≤ R 1 - Submission.rollUpN n a 1 d ∧
      R 1 - Submission.rollUpN n a 1 d ≤
        R 1 * ∏ j ∈ Finset.range d, (1 - 1 / R (j + 1)) := by sorry
