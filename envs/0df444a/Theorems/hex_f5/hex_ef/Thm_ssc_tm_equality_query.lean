-- Prove2me | Theorems.hex_f5.hex_ef.Thm_ssc_tm_equality_query
-- name    : ssc_tm_equality_query
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:19.351042+00:00
-- url     : https://prove2.me/theorems/f5ef5119-6aa6-51ca-a33f-584db86a689e
-- title:
--   The equality predicate on the vertex-query encoding
-- statement:
--   On the full encoded query for any vertex and any list of incident bits, a fixed eight-state single-tape TM computes the one-bit equality predicate in exactly input length plus four transitions using input length plus two cells.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Appendix A, equality vertex evaluator

import Definitions.hex_83.hex_e2.Def_SscEqualityMachine
import Definitions.hex_b7.hex_c1.Def_SscContraction

theorem ssc_tm_equality_query (I : Ssc.D1.Input) (v : Ssc.D1.Vertex I) (args : List Bool) :
    let input := Ssc.D1.query I v args
    Ssc.HaltsUsing Ssc.equalityMachine input (fun out => out=[Ssc.Entry.equal.eval args])
      (input.length+4) (input.length+2) := by sorry
