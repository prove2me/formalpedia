-- Prove2me | solution 1 for BenchmarkComparisons.theorem_1_5
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-10-26T13:49:07.996957+00:00
-- url     : https://prove2.me/submissions/a8b4786b-95f2-46c2-bcba-1635d6c39a00

import Definitions.hex_b6.hex_2d.Def_BenchmarkRelations
import Theorems.hex_72.hex_34.Thm_OperatorCoding_theorem_13_proved

theorem solution : BenchmarkComparisons.OperatorStrictComparison :=
  OperatorCoding.theorem_13_proved
