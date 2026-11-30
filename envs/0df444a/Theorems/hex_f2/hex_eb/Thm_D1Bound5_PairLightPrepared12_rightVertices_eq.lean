-- Prove2me | Theorems.hex_f2.hex_eb.Thm_D1Bound5_PairLightPrepared12_rightVertices_eq
-- name    : D1Bound5.PairLightPrepared12.rightVertices_eq
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:15:33.632655+00:00
-- url     : https://prove2.me/theorems/f2eb72d3-ccfa-43f7-9ab5-a6399ce52183
-- title:
--   Pair Light Prepared12 — right Vertices eq
-- statement:
--   Auxiliary result `PairLightPrepared12.rightVertices_eq` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly12.lean, lines 31-33, SHA-256 f97804cda6000ca5224866d4c03f9dac3bc3dfdcf5a143f857e57e3150616c7e. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_32.hex_3e.Def_D1Bound5_SmallPairGraphInputs12_Definitions_002
import Definitions.hex_c1.hex_0c.Def_D1Bound5_SmallPairLightData12_Definitions_004

section
namespace D1Bound5.PairLightPrepared12
set_option maxRecDepth 100000
set_option maxHeartbeats 0











theorem _root_.D1Bound5.PairLightPrepared12.rightVertices_eq :
    rightVertices = (pairSplitByMask smallPairLarge_12 PairGraphPrepared12.colors).2.map pairLightCoordinates := by sorry







end D1Bound5.PairLightPrepared12
end
