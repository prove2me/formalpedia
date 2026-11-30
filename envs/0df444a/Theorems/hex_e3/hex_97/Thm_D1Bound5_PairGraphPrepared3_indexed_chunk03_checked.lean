-- Prove2me | Theorems.hex_e3.hex_97.Thm_D1Bound5_PairGraphPrepared3_indexed_chunk03_checked
-- name    : D1Bound5.PairGraphPrepared3.indexed_chunk03_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:44:05.446687+00:00
-- url     : https://prove2.me/theorems/e397e8e0-d296-46b2-ae9e-186ac4129f1e
-- title:
--   Indexed mutation-closure certificate for prepared pair 3
-- statement:
--   For prepared pair 3, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both mutation signs use the complete original destination vertex list.
-- source:
--   D1Bound5/SmallPairGraphClosure3Chunk03.lean, lines 9-14, SHA-256 df3d672da5bd40188d32b53eed58e647cf844b8f9a77710385cfab9689492b98. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_87.hex_99.Def_D1Bound5_SmallPairGraphInputs3_Definitions_001
import Definitions.hex_ed.hex_a4.Def_D1Bound5_SmallPairGraphInputs3_Definitions_002
import Definitions.hex_9f.hex_bb.Def_D1Bound5_SmallPairGraphWitnessData3_Definitions_001
import Definitions.hex_ee.hex_d4.Def_D1Bound5_SmallPairGraphWitnessData3_Definitions_003

section
namespace D1Bound5.PairGraphPrepared3
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairGraphPrepared3.indexed_chunk03_checked :
    pairIndexedWitnessesPrefixBool smallPairA_3 smallPairB_3 anchorRoot
      (10^1100) smallPairClosure_3 64
      (witnesses.drop 192) (destinations.drop 192) = true := by sorry

end D1Bound5.PairGraphPrepared3
end
