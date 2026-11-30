-- Prove2me | Theorems.hex_ef.hex_1d.Thm_D1Bound5_firstPair_0_8_checked
-- name    : D1Bound5.firstPair_0_8_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:23:43.361589+00:00
-- url     : https://prove2.me/theorems/ef1d113d-9df1-4e5d-a330-e73dd6f26dcb
-- title:
--   First Pair 0 8 checked
-- statement:
--   Auxiliary result `firstPair_0_8_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/FirstPairData.lean, lines 228-230, SHA-256 7313a343cb5732f1d2357b582d7fff94832a88101669f0b066de7d6ee8e698a5. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_b2.hex_1a.Def_D1Bound5_FirstPairData_Definitions
import Definitions.hex_49.hex_02.Def_D1Bound5_OneSmallFiniteCheck_Definitions
import Definitions.hex_b8.hex_32.Def_D1Bound5_SmallQuadrupleData_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000









































































































theorem _root_.D1Bound5.firstPair_0_8_checked :
    firstPairClassifiedBool smallDisk_0_8 smallDisk_0_8 (firstPairTable 0 8) = true := by sorry





































end D1Bound5
end
