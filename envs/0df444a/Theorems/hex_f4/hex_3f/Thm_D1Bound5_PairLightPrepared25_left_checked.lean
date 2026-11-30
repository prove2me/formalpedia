-- Prove2me | Theorems.hex_f4.hex_3f.Thm_D1Bound5_PairLightPrepared25_left_checked
-- name    : D1Bound5.PairLightPrepared25.left_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:32:22.707272+00:00
-- url     : https://prove2.me/theorems/f43f0484-acf6-42c8-9fd7-ecf939371b5d
-- title:
--   Pair Light Prepared25 — left checked
-- statement:
--   Auxiliary result `PairLightPrepared25.left_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly25.lean, lines 24-29, SHA-256 bd192e00e2176c523d859addb25c5bf30a7494b725c17168d6f36a58f7031fa6. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Algebra.Order.Ring.Abs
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
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9a.hex_15.Def_D1Bound5_PairBipartiteCheck_Definitions
import Definitions.hex_1a.hex_18.Def_D1Bound5_SmallPairGraphInputs25_Definitions_003
import Definitions.hex_b4.hex_67.Def_D1Bound5_SmallPairGraphInputs25_Definitions_004
import Definitions.hex_c9.hex_c3.Def_D1Bound5_SmallPairSieve_1_1_Definitions

section
namespace D1Bound5.PairLightPrepared25
set_option maxRecDepth 100000
set_option maxHeartbeats 0









theorem _root_.D1Bound5.PairLightPrepared25.left_checked :
    pairIndependentBool smallPairSieve_1_1 (pairSplitByMask smallPairLarge_25 PairGraphPrepared25.colors).1 = true := by sorry









end D1Bound5.PairLightPrepared25
end
