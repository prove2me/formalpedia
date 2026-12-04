-- Prove2me | Definitions.hex_52.hex_f7.Def_RectangleTilingsNetworkPeriodNeutral
-- name    : RectangleTilingsNetworkPeriodNeutral
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:26:10.262877+00:00
-- url     : https://prove2.me/theorems/52f7c76f-4ed4-58e1-bc57-48fbe94a5e2e
-- title:
--   RectangleTilingsNetworkPeriodNeutral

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
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Period-neutral physical networks

A regular room and a straight corridor with a period-divisible
transverse side are positively tiled by the actual period bars.
Their disjoint assembly gives exact period charge zero.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem HalfOpenLatticeBox.exists_periodBarTiling (B : HalfOpenLatticeBox 3)
    (M : ℕ+) (axis : Fin 3) (hOrdered : ∀ j, B.lower j ≤ B.upper j)
    (hPeriod : (M : ℤ) ∣ B.upper axis - B.lower axis) :
    FiniteRegionTiling (periodPalette M) B.finsetCells := by
  let R : ↥(periodPalette M) := ⟨axisBar axis M, periodBar_mem M axis⟩
  obtain ⟨tiles, _, hD, hCover⟩ := exists_multipleGridTiling B R hOrdered (fun j => by
    by_cases hj : j = axis
    · subst j
      simpa only [R, axisBar_same] using hPeriod
    · simp only [R, axisBar_other hj]
      exact one_dvd _)
  exact ⟨tiles, hD, hCover⟩

namespace RectilinearNetworkSkeleton

variable {V E : Type} [Fintype V] [Fintype E] (S : RectilinearNetworkSkeleton V E)





end RectilinearNetworkSkeleton

end ContinuousRectangleTilings


