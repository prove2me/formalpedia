-- Prove2me | Theorems.hex_eb.hex_ac.Thm_DynStrings_Supplement_fusion_merge_deadline_contract
-- name    : DynStrings.Supplement.fusion_merge_deadline_contract
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-04T19:30:37.891798+00:00
-- url     : https://prove2.me/theorems/ebac4352-f36a-5f38-9d63-b73296d9c0f9
-- title:
--   Correctness and deadline bounds for incremental fusion-tree merges
-- statement:
--   An incremental merge holds the union of records below the two sibling cursors. Copying the least unseen record of either sibling advances its cursor and reduces the total unseen count by exactly one. If the initial occupancy and work have the stated slack, then a fixed copy quota completes the merge by its deadline while both sources stay above the minimum degree and their combined records fit the replacement.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Appendix A.2. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

namespace DynStrings.Supplement

section
variable {α : Type*} [DecidableEq α]

/-- The destination for one side of a split holds exactly the copied part of
the authoritative source. The first unseen key is at or above the cursor. -/
def fusionCopied (key : α → ℕ) (side : α → Prop) [DecidablePred side]
    (source : Finset α) (cursor : ℕ) : Finset α :=
  source.filter fun item => side item ∧ key item < cursor

/-- Records in either side that have yet to be copied from the source. -/
def fusionUncopied (key : α → ℕ) (source : Finset α) (cursor : ℕ) : Finset α :=
  source.filter fun item => cursor ≤ key item

end

section
variable {α : Type*} [DecidableEq α]

/-- The replacement contains the copied records of both authoritative
siblings. Each sibling can advance its own key cursor. -/
def fusionMergeCopied (key : α → ℕ) (source other : Finset α) (cursor otherCursor : ℕ) : Finset α :=
  fusionCopied key (fun _ => True) source cursor ∪ fusionCopied key (fun _ => True) other otherCursor

def fusionMergeUncopied (key : α → ℕ) (source other : Finset α) (cursor otherCursor : ℕ) : Finset α :=
  fusionUncopied key source cursor ∪ fusionUncopied key other otherCursor

end

end DynStrings.Supplement

open DynStrings.Supplement

def DynStrings.Supplement.FusionMergeDeadlineContract : Prop :=
    (∀ {α : Type} [DecidableEq α] (key : α → ℕ) (source other : Finset α)
      (cursor otherCursor : ℕ) (item : α),
      item ∈ source → item ∉ other → cursor ≤ key item →
      (∀ a ∈ source, cursor ≤ key a → key a ≤ key item → a = item) →
      fusionMergeCopied key source other (key item + 1) otherCursor =
        insert item (fusionMergeCopied key source other cursor otherCursor) ∧
      (fusionMergeUncopied key source other (key item + 1) otherCursor).card =
        (fusionMergeUncopied key source other cursor otherCursor).card - 1) ∧
    (∀ (left right unseen afterUpdate : ℕ → ℕ) (degree capacity copies rounds : ℕ),
      1 ≤ copies → degree + rounds ≤ left 0 → degree + rounds ≤ right 0 →
      left 0 + right 0 + rounds ≤ capacity → left 0 + right 0 ≤ (copies - 1) * rounds →
      unseen 0 ≤ left 0 + right 0 →
      (∀ t < rounds, left t ≤ left (t + 1) + 1) →
      (∀ t < rounds, right t ≤ right (t + 1) + 1) →
      (∀ t < rounds, left (t + 1) + right (t + 1) ≤ left t + right t + 1) →
      (∀ t < rounds, afterUpdate t ≤ unseen t + 1) →
      (∀ t < rounds, unseen (t + 1) ≤ afterUpdate t - copies) →
      unseen rounds = 0 ∧ ∀ t ≤ rounds, degree ≤ left t ∧ degree ≤ right t ∧ left t + right t ≤ capacity)

theorem DynStrings.Supplement.fusion_merge_deadline_contract : DynStrings.Supplement.FusionMergeDeadlineContract := by
  sorry
