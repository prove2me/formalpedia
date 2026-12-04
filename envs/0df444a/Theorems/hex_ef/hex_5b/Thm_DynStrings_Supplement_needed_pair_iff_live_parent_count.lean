-- Prove2me | Theorems.hex_ef.hex_5b.Thm_DynStrings_Supplement_needed_pair_iff_live_parent_count
-- name    : DynStrings.Supplement.needed_pair_iff_live_parent_count
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T19:15:00.714514+00:00
-- url     : https://prove2.me/theorems/ef5b8933-b702-5515-adcf-5ea1b5e7c7ee
-- title:
--   Needed order entries from live parent-slot counts
-- statement:
--   An order entry for a symbol is needed exactly at an even active round after its creation and no later than the creation round of a live parent record holding one of its child slots. Live parent records are deduplicated across the current collection. A run contributes one owned child slot and a tuple contributes all of its slots, including repeated references.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Section 7.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_d9.hex_68.Def_DynStrings_Supplement_NeededPairs

open DynStrings DynStrings.Supplement

theorem DynStrings.Supplement.needed_pair_iff_live_parent_count {α : Type} [DecidableEq α] (lt : Nat → StrSym α → StrSym α → Prop) (orders : IsOrderFamily lt) (W : Multiset (List α)) (A : StrSym α) (k : Nat) : (A, k) ∈ neededPairs lt W ↔ Even k ∧ 2 ≤ k ∧ Active k A ∧ A.cr < k ∧ (∃ r : Nat, k ≤ r ∧ 0 < Finset.sum (W.toFinset.biUnion (grammar lt)) (fun P => if P.cr = r then List.count A (match P with | .term _ => [] | .run child _ => [child] | .tuple children => children) else 0)) := by sorry
