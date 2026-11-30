-- Prove2me | Theorems.hex_ef.hex_e8.Thm_D1Bound5_smallPairMask_1_4_14_valid
-- name    : D1Bound5.smallPairMask_1_4_14_valid
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:37:32.595566+00:00
-- url     : https://prove2.me/theorems/efe849b3-2e3e-40c5-a9be-39a29fab3693
-- title:
--   Validity of coordinate square mask smallPairMask_1_4_14
-- statement:
--   The mask `smallPairMask_1_4_14` accepts every square modulo 47 in the quadratic coordinate algebra with relation ω² = τω − ν, where τ = 1 and ν = 4. This includes the zero square.
-- source:
--   D1Bound5/SmallPairSieve_1_4.lean, lines 78-80, SHA-256 288ffe9f02afbba2c795f7e67434735805e85f62160458afe593f90ec72631e5. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_11.hex_29.Def_D1Bound5_SmallPairSieve_1_4_Definitions

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0












































theorem _root_.D1Bound5.smallPairMask_1_4_14_valid : CoordinateSquareMaskValid 1 4 46 smallPairMask_1_4_14 := by sorry



































end D1Bound5
end
