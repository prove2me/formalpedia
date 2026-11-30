-- Prove2me | Theorems.hex_e4.hex_5d.Thm_D1Bound5_PairGraphPrepared48_indexed_chunk03_checked
-- name    : D1Bound5.PairGraphPrepared48.indexed_chunk03_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:40:29.249675+00:00
-- url     : https://prove2.me/theorems/e45de69b-d294-466b-8a50-8537f21240ae
-- title:
--   Indexed mutation-closure certificate for prepared pair 48
-- statement:
--   For prepared pair 48, the indexed closure certificate succeeds for at most `128` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Full original vertex list and both signs; only aligned row lists are sliced.
-- source:
--   D1Bound5/SmallPairGraphClosure48Chunk03.lean, lines 9-14, SHA-256 9b15107a2ba5c0f7af11208d0c7a5d9f215b1fb45d58b8aa06b580517a0f5c01. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_7c.hex_dc.Def_D1Bound5_PairClosureIndexedChunks_Definitions
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_dc.hex_8b.Def_D1Bound5_SmallPairGraphInputs48_Definitions_001
import Definitions.hex_a9.hex_ed.Def_D1Bound5_SmallPairGraphWitnessData48_Definitions_001
import Definitions.hex_47.hex_f4.Def_D1Bound5_SmallPairGraphWitnessData48_Definitions_003

section
namespace D1Bound5.PairGraphPrepared48
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairGraphPrepared48.indexed_chunk03_checked :
    pairIndexedWitnessesPrefixBool smallPairA_48 smallPairB_48 anchorRoot
      (10^1100) smallPairClosure_48 128
      (witnesses.drop 384) (destinations.drop 384) = true := by sorry

end D1Bound5.PairGraphPrepared48
end
