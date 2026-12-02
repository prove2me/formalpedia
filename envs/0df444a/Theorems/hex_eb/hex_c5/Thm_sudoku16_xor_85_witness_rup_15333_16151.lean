-- Prove2me | Theorems.hex_eb.hex_c5.Thm_sudoku16_xor_85_witness_rup_15333_16151
-- name    : sudoku16_xor_85_witness_rup_15333_16151
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T19:57:10.837149+00:00
-- url     : https://prove2.me/theorems/ebc5a8e6-8373-53a7-bc8e-a58c9a45606e
-- title:
--   Clauses 15333 through 16151 follow in the 85-clue Sudoku uniqueness certificate
-- statement:
--   If an assignment satisfies every clause with index below 15333, it satisfies all clauses below 16152. Every new clause follows by reverse unit propagation from earlier clauses. This block checks 43955 references. [The uniqueness theorem](https://prove2.me/theorems/ab12edb3-3746-5184-8e5e-c6694d72879e).
-- source:
--   Finite uniqueness certificate for the displayed puzzle, https://prove2.me/theorems/ab12edb3-3746-5184-8e5e-c6694d72879e

import Definitions.hex_74.hex_72.Def_sudoku16_xor_85_witness_clause_model

theorem sudoku16_xor_85_witness_rup_15333_16151 (p : Nat → Prop) (before : ∀ i < 15333, sudoku16_xor_85_witness_clause_model p i) : ∀ i < 16152, sudoku16_xor_85_witness_clause_model p i := by sorry
