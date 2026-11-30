-- Prove2me | Theorems.hex_fa.hex_00.Thm_RSGRecognition_three_sat_hard
-- name    : RSGRecognition.three_sat_hard
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-27T19:13:08.528742+00:00
-- url     : https://prove2.me/theorems/fa00fec1-a1c6-4aa9-88d6-94e966cb6cb9
-- title:
--   NP-hardness of the encoded $3$-SAT benchmark
-- statement:
--   Every language in $\mathsf{NP}$ polynomial-time many-one reduces to the language of satisfiable three-literal CNF formulas under the stated binary encoding.
-- source:
--   Cook, The Complexity of Theorem-Proving Procedures, STOC 1971, https://www.cs.toronto.edu/~sacook/homepage/1971.pdf; Karp, Reducibility Among Combinatorial Problems, 1972, Theorem 3, https://doi.org/10.1007/978-1-4684-2001-2_9.

import Definitions.hex_7d.hex_98.Def_rsg_recognition_core

namespace RSGRecognition

theorem three_sat_hard : NPHard threeSAT := by sorry

end RSGRecognition
