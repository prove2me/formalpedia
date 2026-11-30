-- Prove2me | Theorems.hex_db.hex_dd.Thm_D1Bound5_PairGraphPrepared48_indexed_chunk04_checked
-- name    : D1Bound5.PairGraphPrepared48.indexed_chunk04_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:46:18.364936+00:00
-- url     : https://prove2.me/theorems/dbddc311-c897-495d-8f80-54ccc405f11f
-- title:
--   Indexed mutation-closure certificate for prepared pair 48
-- statement:
--   For prepared pair 48, the indexed closure certificate succeeds for at most `128` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Full original vertex list and both signs; only aligned row lists are sliced.
-- source:
--   D1Bound5/SmallPairGraphClosure48Chunk04.lean, lines 9-14, SHA-256 b606fd1fed0841d24bacc6b591be03ce5996859fff66ef7d98fec58be6082626. Project: https://github.com/tomislav-math/d1-bound5-lean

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


theorem _root_.D1Bound5.PairGraphPrepared48.indexed_chunk04_checked :
    pairIndexedWitnessesPrefixBool smallPairA_48 smallPairB_48 anchorRoot
      (10^1100) smallPairClosure_48 128
      (witnesses.drop 512) (destinations.drop 512) = true := by sorry

end D1Bound5.PairGraphPrepared48
end
