-- Prove2me | Theorems.hex_e4.hex_20.Thm_D1Bound5_smallPairRepresentative_2_graph_property
-- name    : D1Bound5.smallPairRepresentative_2_graph_property
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:28:17.207452+00:00
-- url     : https://prove2.me/theorems/e420a19d-8e8a-4660-abc4-dd7857753517
-- title:
--   Small Pair Representative 2 graph property
-- statement:
--   The full triangle exclusion for manuscript representative 2.
-- source:
--   D1Bound5/SmallPairRepresentativeProperties.lean, lines 25-38, SHA-256 6d91ecadbf268974200a4e7e5af3072ebb818b8de5c7dae6b1c9885553a2067e. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_d2.hex_99.Def_D1Bound5_SmallPairGraphData2_Definitions_001
import Definitions.hex_1f.hex_8d.Def_D1Bound5_SmallPairGraphSymmetry_Definitions

section
open scoped NumberField
open Module

namespace D1Bound5
open QuadInt




theorem _root_.D1Bound5.smallPairRepresentative_2_graph_property
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (phi : K →+* ℂ)
    (e : QuadInt 0 1 ≃+* 𝓞 K) :
    SmallPairGraphProperty {smallPairA_2,smallPairB_2} := by sorry





























































































end D1Bound5
end
