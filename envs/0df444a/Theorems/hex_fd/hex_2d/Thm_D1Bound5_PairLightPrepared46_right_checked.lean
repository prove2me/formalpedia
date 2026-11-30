-- Prove2me | Theorems.hex_fd.hex_2d.Thm_D1Bound5_PairLightPrepared46_right_checked
-- name    : D1Bound5.PairLightPrepared46.right_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:32:11.743768+00:00
-- url     : https://prove2.me/theorems/fd2dbe92-6546-4ed9-a980-261c879a7acb
-- title:
--   Pair Light Prepared46 — right checked
-- statement:
--   Auxiliary result `PairLightPrepared46.right_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly46.lean, lines 42-47, SHA-256 6e234132c97201897fc0a7fb8b6edd79e6ed62c8792a7bf0786831c44ea7aefb. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_03.hex_02.Def_D1Bound5_SmallPairGraphInputs46_Definitions_002
import Definitions.hex_64.hex_17.Def_D1Bound5_SmallPairSieve_1_6_Definitions

section
namespace D1Bound5.PairLightPrepared46
set_option maxRecDepth 100000
set_option maxHeartbeats 0

















theorem _root_.D1Bound5.PairLightPrepared46.right_checked :
    pairIndependentBool smallPairSieve_1_6 (pairSplitByMask smallPairLarge_46 PairGraphPrepared46.colors).2 = true := by sorry

end D1Bound5.PairLightPrepared46
end
