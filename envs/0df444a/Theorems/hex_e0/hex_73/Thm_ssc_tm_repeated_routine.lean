-- Prove2me | Theorems.hex_e0.hex_73.Thm_ssc_tm_repeated_routine
-- name    : ssc_tm_repeated_routine
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:40.614715+00:00
-- url     : https://prove2.me/theorems/e07354b6-0aed-5f6f-88fa-b034f2ce798c
-- title:
--   Independent time and space bounds for repeated word procedures
-- statement:
--   A fixed processor executes any number of rounds using space bounded by the largest round, its work and the raw input size. The transition bound also accounts for tests between rounds.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_bb.hex_aa.Def_SscRepeatedProgram

open Ssc Ssc.WordCode Ssc.StackCode

theorem ssc_tm_repeated_routine {k : ℕ} (p : Proc (k+1)) (test : Fin (k+1)) :
    ∃ (q : ℕ) (M : Machine q), ∀ (word : List Symbol) (B H count : ℕ) (out : Store (k+1)),
      Symbol.blank∉word → Rounds p test B H (initialBanks k word) count out →
      let n := word.length
      let peak := (k+4)*(B+1)+H+1
      ∃ t≤3*n*(n+1)+8*n+3*(k+3)+8+8*(peak+1)*((H+2)*count),
        HaltsUsing M word (fun bits => bits=out 0) t (2*n+peak+3) := by sorry
