-- Prove2me | Theorems.hex_fb.hex_4b.Thm_sudoku16_xor_85_witness_rup_21069_21891
-- name    : sudoku16_xor_85_witness_rup_21069_21891
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T20:02:50.466152+00:00
-- url     : https://prove2.me/theorems/fb4b945e-6cf9-5b8d-9c12-3505dc74673e
-- title:
--   Clauses 21069 through 21891 follow in the 85-clue Sudoku uniqueness certificate
-- statement:
--   If an assignment satisfies every clause with index below 21069, it satisfies all clauses below 21892. Every new clause follows by reverse unit propagation from earlier clauses. This block checks 43989 references. [The uniqueness theorem](https://prove2.me/theorems/ab12edb3-3746-5184-8e5e-c6694d72879e).
-- source:
--   Finite uniqueness certificate for the displayed puzzle, https://prove2.me/theorems/ab12edb3-3746-5184-8e5e-c6694d72879e

import Definitions.hex_74.hex_72.Def_sudoku16_xor_85_witness_clause_model

theorem sudoku16_xor_85_witness_rup_21069_21891 (p : Nat → Prop) (before : ∀ i < 21069, sudoku16_xor_85_witness_clause_model p i) : ∀ i < 21892, sudoku16_xor_85_witness_clause_model p i := by sorry
