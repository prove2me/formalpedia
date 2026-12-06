-- Prove2me | Theorems.hex_f5.hex_2a.Thm_ssc_tm_equality_word
-- name    : ssc_tm_equality_word
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:06.188869+00:00
-- url     : https://prove2.me/theorems/f52a2991-9ad5-5545-a34f-ad247fa6a6a1
-- title:
--   Single-pass TM for a separator and Boolean arguments
-- statement:
--   On any blank-free header followed by a separator and Boolean arguments, the eight-state machine writes exactly the equality predicate, taking input length plus four actual TM0 transitions and at most input length plus two cells.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Appendix A, equality vertex evaluator

import Definitions.hex_83.hex_e2.Def_SscEqualityMachine

theorem ssc_tm_equality_word (header : List Ssc.Symbol) (args : List Bool) (valid : Ssc.Symbol.blank ∉ header) :
    let input := header++Ssc.Symbol.sep::args.map Ssc.bit
    Ssc.HaltsUsing Ssc.equalityMachine input (fun out => out=[Ssc.Entry.equal.eval args])
      (input.length+4) (input.length+2) := by sorry
