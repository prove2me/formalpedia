-- Prove2me | Theorems.hex_5e.hex_8f.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayBoundary_reflect_preparedCollaredCap
-- name    : ContinuousRectangleTilings.ProjectedArray.ArrayBoundary.reflect_preparedCollaredCap
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:01:21.877746+00:00
-- url     : https://prove2.me/theorems/5e8f1f14-12f6-54bf-afd0-e552db0dd3e1
-- title:
--   Reflecting a positive collared cap with its actual arrays
-- statement:
--   Reflect a positive upper-cap complement in time to obtain a positive lower-facing array stage with the given arrays as input and an empty output boundary. The ports retain their exact projected footprints, normal axes and side lengths and meet the lower time face.
-- source:
--   Lean project Theorems/RectangleTilingsReflectActualCollaredCap.lean, lines 14–87. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_ea.hex_51.Def_RectangleTilingsProtectedFinalArrayCapStage
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Reflect a collared cap without reselecting any array carrier or height. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary
end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

open scoped Classical

theorem ContinuousRectangleTilings.ProjectedArray.ArrayBoundary.reflect_preparedCollaredCap {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    (A : ArrayBoundary P movie scale) (base physical : Finset (Site 3))
    (start : ℤ) (height upper bound : ℕ) (U : Finset (Site 4))
    (S : LiteralMoviePorts M movie (start + (height : ℤ)) upper bound true U)
    (hHeight : ∀ p ∈ A.carriers, A.height p = height)
    (hArray : A.footprintSupport ⊆ base) (hPhysical : physical ⊆ base)
    (hApart : Disjoint A.footprintSupport physical) :
    let patched := extrudedRegion movie start height (base \ (physical ∪ A.footprintSupport))
    let center := start + (start + (height : ℤ))
    let channels := reflectRegion movie center U
    U ⊆ patched → FiniteRegionTiling P (patched \ U) →
    ∃ T : LiteralMoviePorts M movie start upper bound false channels,
    ∃ e : Fin T.count ≃ Fin S.count,
      (∀ p, T.footprint p = S.footprint (e p) ∧ T.normal p = S.normal (e p) ∧
        ∀ j, (T.box p).upper j - (T.box p).lower j = (S.box (e p)).upper j - (S.box (e p)).lower j) ∧
      PositiveArrayStage base A (ArrayBoundary.empty P movie scale)
        (extrudedRegion movie start height physical ∪ channels) start height := by sorry
