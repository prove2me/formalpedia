-- Prove2me | Theorems.hex_e2.hex_ff.Thm_D1Bound5_PairGraphPrepared46_indexed_checked
-- name    : D1Bound5.PairGraphPrepared46.indexed_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:07:06.015175+00:00
-- url     : https://prove2.me/theorems/e2ffe549-fc03-4f43-9922-f17becc5b7d7
-- title:
--   Pair Graph Prepared46 — indexed checked
-- statement:
--   Auxiliary result `PairGraphPrepared46.indexed_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure46.lean, lines 21-102, SHA-256 6056b2f3c92c747b1c642de914093c1a45e0bf52524cd2c571fb9d9b281c9c7c. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_fb.hex_8c.Def_D1Bound5_SmallPairGraphInputs46_Definitions_001
import Definitions.hex_db.hex_4f.Def_D1Bound5_SmallPairGraphWitnessData46_Definitions_001
import Definitions.hex_d8.hex_72.Def_D1Bound5_SmallPairGraphWitnessData46_Definitions_003

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared46

theorem _root_.D1Bound5.PairGraphPrepared46.indexed_checked :
    pairClosureIndexedWitnessBool smallPairA_46 smallPairB_46 anchorRoot
      (10^1100) smallPairClosure_46 witnesses destinations = true := by sorry



end D1Bound5
end
