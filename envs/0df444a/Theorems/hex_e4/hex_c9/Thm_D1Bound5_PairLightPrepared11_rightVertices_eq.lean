-- Prove2me | Theorems.hex_e4.hex_c9.Thm_D1Bound5_PairLightPrepared11_rightVertices_eq
-- name    : D1Bound5.PairLightPrepared11.rightVertices_eq
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:23:30.267759+00:00
-- url     : https://prove2.me/theorems/e4c9b853-a5c5-4bd1-a0c1-c297bad9add8
-- title:
--   Pair Light Prepared11 — right Vertices eq
-- statement:
--   Auxiliary result `PairLightPrepared11.rightVertices_eq` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly11.lean, lines 31-33, SHA-256 e7005de29879d0c1f756e05b4ab6bb8008ac22743be8e6172cf5d11c233a7754. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_11.hex_23.Def_D1Bound5_PairLightArithmeticBridge_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_98.hex_00.Def_D1Bound5_SmallPairGraphInputs11_Definitions_002
import Definitions.hex_9b.hex_c8.Def_D1Bound5_SmallPairLightData11Right_Definitions_001

section
namespace D1Bound5.PairLightPrepared11
set_option maxRecDepth 100000
set_option maxHeartbeats 0











theorem _root_.D1Bound5.PairLightPrepared11.rightVertices_eq :
    rightVertices = (pairSplitByMask smallPairLarge_11 PairGraphPrepared11.colors).2.map pairLightCoordinates := by sorry







end D1Bound5.PairLightPrepared11
end
