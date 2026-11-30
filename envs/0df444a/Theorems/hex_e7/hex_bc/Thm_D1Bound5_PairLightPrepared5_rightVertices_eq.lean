-- Prove2me | Theorems.hex_e7.hex_bc.Thm_D1Bound5_PairLightPrepared5_rightVertices_eq
-- name    : D1Bound5.PairLightPrepared5.rightVertices_eq
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:15:11.709661+00:00
-- url     : https://prove2.me/theorems/e7bcb8e8-8a79-496f-9508-625d384eef8a
-- title:
--   Pair Light Prepared5 — right Vertices eq
-- statement:
--   Auxiliary result `PairLightPrepared5.rightVertices_eq` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly5.lean, lines 31-33, SHA-256 3040aaa1038e59a2ab708ae9b5d6455e78149d1c25343b2073fd56134918c6f8. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_21.hex_ea.Def_D1Bound5_SmallPairGraphInputs5_Definitions_003
import Definitions.hex_3d.hex_b9.Def_D1Bound5_SmallPairGraphInputs5_Definitions_004
import Definitions.hex_1c.hex_de.Def_D1Bound5_SmallPairLightData5RightVertices_Definitions

section
namespace D1Bound5.PairLightPrepared5
set_option maxRecDepth 100000
set_option maxHeartbeats 0











theorem _root_.D1Bound5.PairLightPrepared5.rightVertices_eq :
    rightVertices = (pairSplitByMask smallPairLarge_5 PairGraphPrepared5.colors).2.map pairLightCoordinates := by sorry







end D1Bound5.PairLightPrepared5
end
