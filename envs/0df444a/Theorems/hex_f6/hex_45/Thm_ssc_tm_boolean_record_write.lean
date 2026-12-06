-- Prove2me | Theorems.hex_f6.hex_45.Thm_ssc_tm_boolean_record_write
-- name    : ssc_tm_boolean_record_write
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:59.458265+00:00
-- url     : https://prove2.me/theorems/f6458020-084a-5174-bbd8-55ce9e1037b9
-- title:
--   Write a Boolean residue between arbitrary surrounding tape words
-- statement:
--   A nine-state single-tape machine turns a Boolean bit and a positive unary precision P into its P output bits. It returns to the first result bit in precisely 3P plus 4 transitions and preserves the surrounding tape.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Theorem A.1, encoded Boolean vertex evaluator

import Definitions.hex_60.hex_e6.Def_SscBooleanRecordMachine

theorem ssc_tm_boolean_record_write (b : Bool) (k : ℕ) (L R : List Ssc.Symbol) (p : ℤ) :
    let word := Ssc.bit b::Ssc.unary (k+1)++R
    let out := Ssc.bit b::(List.replicate k Ssc.Symbol.zero++Ssc.Symbol.sep::R)
    Ssc.Segment Ssc.booleanRecordMachine p (p+k+2) (Ssc.booleanRecordCfg 0 L word p) (3*(k+1)+4)
      (Ssc.booleanRecordCfg 8 (.sep::L) out (p+1)) := by sorry
