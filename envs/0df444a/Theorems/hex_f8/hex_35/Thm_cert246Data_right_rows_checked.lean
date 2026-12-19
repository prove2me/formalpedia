-- Prove2me | Theorems.hex_f8.hex_35.Thm_cert246Data_right_rows_checked
-- name    : cert246Data.right_rows_checked
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:25:04.942948+00:00
-- url     : https://prove2.me/theorems/f835bb01-46e1-5dac-9df4-57a139838ab0
-- title:
--   All 172 marginal rows pass the signed contraction and support checks
-- statement:
--   All 172 marginal rows pass the signed contraction and support checks. The checked predicate is CertRhsRowCorrect for each of the 172 indices in its range.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/RHS/Defs.lean and Sparse/RhsCommands.lean. Explicit finite cases replace generated declarations.

import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps PrimeGaps.Gap246

theorem cert246Data.right_rows_checked (i : ℕ) (hi : i < 172) : CertRhsRowCorrect i := by sorry
