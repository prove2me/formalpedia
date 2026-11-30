-- Prove2me | Theorems.hex_ec.hex_5a.Thm_D1Bound5_PairLightPrepared24_rightVertices_eq
-- name    : D1Bound5.PairLightPrepared24.rightVertices_eq
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:15:34.446574+00:00
-- url     : https://prove2.me/theorems/ec5a37ec-bb18-4124-994f-5eac4861151f
-- title:
--   Pair Light Prepared24 — right Vertices eq
-- statement:
--   Auxiliary result `PairLightPrepared24.rightVertices_eq` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly24.lean, lines 31-33, SHA-256 5d6d18f9f1f129e5028b73c72098f606d4d4c2a27b0cd91b2ca88e200d120df8. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_81.hex_54.Def_D1Bound5_SmallPairGraphInputs24_Definitions_003
import Definitions.hex_a7.hex_91.Def_D1Bound5_SmallPairGraphInputs24_Definitions_004
import Definitions.hex_ac.hex_65.Def_D1Bound5_SmallPairLightData24RightVertices_Definitions

section
namespace D1Bound5.PairLightPrepared24
set_option maxRecDepth 100000
set_option maxHeartbeats 0











theorem _root_.D1Bound5.PairLightPrepared24.rightVertices_eq :
    rightVertices = (pairSplitByMask smallPairLarge_24 PairGraphPrepared24.colors).2.map pairLightCoordinates := by sorry







end D1Bound5.PairLightPrepared24
end
