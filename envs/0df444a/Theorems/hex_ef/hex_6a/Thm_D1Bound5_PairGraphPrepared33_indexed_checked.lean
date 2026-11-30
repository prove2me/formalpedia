-- Prove2me | Theorems.hex_ef.hex_6a.Thm_D1Bound5_PairGraphPrepared33_indexed_checked
-- name    : D1Bound5.PairGraphPrepared33.indexed_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:19:58.602261+00:00
-- url     : https://prove2.me/theorems/ef6a8dc5-e489-4746-9988-8ed591df51c3
-- title:
--   Pair Graph Prepared33 — indexed checked
-- statement:
--   Auxiliary result `PairGraphPrepared33.indexed_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure33.lean, lines 15-72, SHA-256 1db027bd30adce0ca5b3f438da60511eb55e9708511b55b07d7f869be862fafb. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_d9.hex_ed.Def_D1Bound5_SmallPairGraphInputs33_Definitions_001
import Definitions.hex_63.hex_b8.Def_D1Bound5_SmallPairGraphWitnessData33_Definitions_001
import Definitions.hex_65.hex_24.Def_D1Bound5_SmallPairGraphWitnessData33_Definitions_003

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared33

theorem _root_.D1Bound5.PairGraphPrepared33.indexed_checked :
    pairClosureIndexedWitnessBool smallPairA_33 smallPairB_33 anchorRoot
      (10^1100) smallPairClosure_33 witnesses destinations = true := by sorry



end D1Bound5
end
