-- Prove2me | Theorems.hex_dc.hex_c8.Thm_D1Bound5_PairLightPrepared17_leftVertices_eq
-- name    : D1Bound5.PairLightPrepared17.leftVertices_eq
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:15:50.079441+00:00
-- url     : https://prove2.me/theorems/dcc8934e-7e4b-48f0-b1e3-abe1b03f4531
-- title:
--   Pair Light Prepared17 — left Vertices eq
-- statement:
--   Auxiliary result `PairLightPrepared17.leftVertices_eq` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly17.lean, lines 13-15, SHA-256 4a4c3cceb1e234d5a7ca9081233a76921a24091b498fb613e4d351fee3c72181. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_06.hex_19.Def_D1Bound5_SmallPairGraphInputs17_Definitions_002
import Definitions.hex_d5.hex_b1.Def_D1Bound5_SmallPairLightData17_Definitions_001

section
namespace D1Bound5.PairLightPrepared17
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.D1Bound5.PairLightPrepared17.leftVertices_eq :
    leftVertices = (pairSplitByMask smallPairLarge_17 PairGraphPrepared17.colors).1.map pairLightCoordinates := by sorry















end D1Bound5.PairLightPrepared17
end
