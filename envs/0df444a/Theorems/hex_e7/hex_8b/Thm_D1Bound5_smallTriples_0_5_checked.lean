-- Prove2me | Theorems.hex_e7.hex_8b.Thm_D1Bound5_smallTriples_0_5_checked
-- name    : D1Bound5.smallTriples_0_5_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:44:59.811203+00:00
-- url     : https://prove2.me/theorems/e78bb6ed-0e36-4adb-b638-12da2dac8e1e
-- title:
--   Small Triples 0 5 checked
-- statement:
--   Auxiliary result `smallTriples_0_5_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallTripleData.lean, lines 161-163, SHA-256 d79644481c842f2a40b2f5554666f54fa185f12915c38d31e4f1b24ec16844da. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_b8.hex_32.Def_D1Bound5_SmallQuadrupleData_Definitions
import Definitions.hex_af.hex_20.Def_D1Bound5_SmallTripleCheck_Definitions
import Definitions.hex_36.hex_bc.Def_D1Bound5_SmallTripleData_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000










































theorem _root_.D1Bound5.smallTriples_0_5_checked :
    smallTripleClassifiedBool smallDisk_0_5 (smallTripleTable 0 5) = true := by sorry

















































end D1Bound5
end
