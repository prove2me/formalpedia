-- Prove2me | Theorems.hex_ff.hex_15.Thm_D1Bound5_PairGraphPrepared36_indexed_coverage_checked
-- name    : D1Bound5.PairGraphPrepared36.indexed_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:06:51.236994+00:00
-- url     : https://prove2.me/theorems/ff151e95-4ff3-43dd-b1a7-a1364ef2f9bf
-- title:
--   Pair Graph Prepared36 — indexed coverage checked
-- statement:
--   Auxiliary result `PairGraphPrepared36.indexed_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure36Coverage.lean, lines 9-29, SHA-256 87fdb24805818e4fcc53210f223b225e15bbeb2fb2e28e6b45d3588621957774. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_42.hex_c1.Def_D1Bound5_SmallPairGraphInputs36_Definitions_001
import Definitions.hex_ea.hex_ca.Def_D1Bound5_SmallPairGraphInputs36_Definitions_002
import Definitions.hex_db.hex_7a.Def_D1Bound5_SmallPairGraphWitnessData36_Definitions_001
import Definitions.hex_78.hex_e2.Def_D1Bound5_SmallPairGraphWitnessData36_Definitions_003

section
namespace D1Bound5.PairGraphPrepared36
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairGraphPrepared36.indexed_coverage_checked :
    decide (anchorRoot * anchorRoot = smallPairA_36 * smallPairB_36 + 1 ∧
      witnesses.map PairRootWitness.vertex = smallPairClosure_36) = true := by sorry

end D1Bound5.PairGraphPrepared36
end
