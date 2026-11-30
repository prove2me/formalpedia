-- Prove2me | Theorems.hex_e8.hex_ce.Thm_D1Bound5_smallPairMask_1_2_9_valid
-- name    : D1Bound5.smallPairMask_1_2_9_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:38:18.966105+00:00
-- url     : https://prove2.me/theorems/e8cea536-62be-46b7-984c-af11ff7a4ee3
-- title:
--   Validity of coordinate square mask smallPairMask_1_2_9
-- statement:
--   The mask `smallPairMask_1_2_9` accepts every square modulo 29 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 1 and ν = 2. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_1_2.lean, lines 53-55, SHA-256 0e06eb108afce10f63dd87b8402973d477820e1a7d76cfa29f8e0be3d77d5235. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_7b.hex_e7.Def_D1Bound5_SmallPairSieve_1_2_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0





























theorem _root_.D1Bound5.smallPairMask_1_2_9_valid : CoordinateSquareMaskValid 1 2 28 smallPairMask_1_2_9 := by sorry


















































end D1Bound5
end
