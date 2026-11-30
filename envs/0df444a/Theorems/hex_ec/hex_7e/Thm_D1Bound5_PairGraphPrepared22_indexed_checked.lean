-- Prove2me | Theorems.hex_ec.hex_7e.Thm_D1Bound5_PairGraphPrepared22_indexed_checked
-- name    : D1Bound5.PairGraphPrepared22.indexed_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:23:27.475902+00:00
-- url     : https://prove2.me/theorems/ec7e311f-bbfd-4846-bd2c-90be319bb8a5
-- title:
--   Pair Graph Prepared22 — indexed checked
-- statement:
--   Auxiliary result `PairGraphPrepared22.indexed_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure22.lean, lines 19-103, SHA-256 1ad5c144188014238a603cfc8b0bd2d1c22589652257fbede20b4eafce2a9f80. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_c2.hex_09.Def_D1Bound5_SmallPairGraphInputs22_Definitions_001
import Definitions.hex_ab.hex_8d.Def_D1Bound5_SmallPairGraphInputs22_Definitions_002
import Definitions.hex_52.hex_c7.Def_D1Bound5_SmallPairGraphWitnessData22_Definitions_001
import Definitions.hex_8d.hex_af.Def_D1Bound5_SmallPairGraphWitnessData22_Definitions_003

section
set_option autoImplicit false

namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared22

theorem _root_.D1Bound5.PairGraphPrepared22.indexed_checked :
    pairClosureIndexedWitnessBool smallPairA_22 smallPairB_22 anchorRoot
      (10^1100) smallPairClosure_22 witnesses destinations = true := by sorry



end D1Bound5
end
