-- Prove2me | Theorems.hex_f2.hex_62.Thm_D1Bound5_smallTripleFilter_7_checked
-- name    : D1Bound5.smallTripleFilter_7_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:37:13.248709+00:00
-- url     : https://prove2.me/theorems/f262f30a-398b-4a4a-8829-bb3ddbf132d7
-- title:
--   Small Triple Filter 7 checked
-- statement:
--   Auxiliary result `smallTripleFilter_7_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallTripleExtensionData7.lean, lines 141-144, SHA-256 784947cee6255504e305aae62572ff2231ec8392139ceb2d3615de8ad4f2c5f3. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_a5.hex_13.Def_D1Bound5_SmallTripleExtensionData7_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000













theorem _root_.D1Bound5.smallTripleFilter_7_checked :
    tripleExtensionFilterBool smallTripleAnchorA_7 smallTripleAnchorB_7
      smallTripleAnchorC_7 smallTriplePairClosure_7 smallTripleAllowed_7 = true := by sorry



end D1Bound5
end
