-- Prove2me | Theorems.hex_df.hex_48.Thm_Prove2MeFranklCyclicSpanFour_half_frequency
-- name    : Prove2MeFranklCyclicSpanFour.half_frequency
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:38:27.214187+00:00
-- url     : https://prove2.me/theorems/df483039-f1b6-582d-93e7-65d8b3ba98e3
-- title:
--   An abundant point at every cycle length
-- statement:
--   For any cycle of n vertices, with at least one nonempty generator, if each generator lies in at most four consecutive circular positions then some vertex belongs to at least half of all distinct unions. [Original source](https://arxiv.org/abs/2607.24414) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/frankl-generator-families/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/docs/frankl-fc-formalization.md)
-- source:
--   Frankl’s union-closed sets conjecture, arbitrary cyclic span-four subclass, https://arxiv.org/abs/2607.24414

import Definitions.hex_a6.hex_c3.Def_Prove2MeFranklCyclicSpanFour

open Prove2MeFranklCyclicSpanFour

open scoped BigOperators

theorem Prove2MeFranklCyclicSpanFour.half_frequency (n : ℕ) (F : Finset (Finset (Fin n)))
    (hNonempty : ∃ B ∈ F, B.Nonempty) (hSpan : ∀ B ∈ F, SpanFour B) :
    ∃ x : Fin n, (Generated F).card ≤ 2*frequency F x := by sorry
