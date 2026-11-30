-- Prove2me | Theorems.hex_e9.hex_20.Thm_D1Bound5_PairGraphPrepared1_indexed_coverage_checked
-- name    : D1Bound5.PairGraphPrepared1.indexed_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:34:29.182806+00:00
-- url     : https://prove2.me/theorems/e92051d2-3ab8-4bba-9137-c115dd6f8fcd
-- title:
--   Pair Graph Prepared1 — indexed coverage checked
-- statement:
--   Auxiliary result `PairGraphPrepared1.indexed_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure1Coverage.lean, lines 9-29, SHA-256 dd36a8f7cad26f49608937d9a5058c9682d3a56fae9424d312be176642b03d83. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_d2.hex_54.Def_D1Bound5_SmallPairGraphInputs1_Definitions_001
import Definitions.hex_82.hex_a3.Def_D1Bound5_SmallPairGraphWitnessData1_Definitions_001
import Definitions.hex_b7.hex_67.Def_D1Bound5_SmallPairGraphWitnessData1_Definitions_003

section
namespace D1Bound5.PairGraphPrepared1
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairGraphPrepared1.indexed_coverage_checked :
    decide (anchorRoot * anchorRoot = smallPairA_1 * smallPairB_1 + 1 ∧
      witnesses.map PairRootWitness.vertex = smallPairClosure_1) = true := by sorry

end D1Bound5.PairGraphPrepared1
end
