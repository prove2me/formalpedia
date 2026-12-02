-- Prove2me | Theorems.hex_fa.hex_6b.Thm_SurrealSumMission_sum_zero
-- name    : SurrealSumMission_sum_zero
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:15:13.506147+00:00
-- url     : https://prove2.me/theorems/fa6b3104-3e94-5809-9062-f5a592d11ee4
-- title:
--   The sum of the zero family
-- statement:
--   Every summation operator sends the family that is constantly zero to $0$. This follows from additivity alone, by cancelling $S(0)=S(0)+S(0)$.
-- source:
--   Formalization derived from the SurrealSum Lean project and surgenclass.tex.

import Mathlib
import Mathlib.SetTheory.Ordinal.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp
import Definitions.hex_54.hex_79.Def_SurrealSumMission_GeneticFunction
import Definitions.hex_04.hex_17.Def_SurrealSumMission_OrdinalLike

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem SurrealSumMission_sum_zero (S : SurrealSumMission_SumOp F) :
    S.S (fun _ => 0) = 0 := by sorry
