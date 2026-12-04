-- Prove2me | Definitions.hex_63.hex_c7.Def_RectangleTilingsTrimmedCohortArrays
-- name    : RectangleTilingsTrimmedCohortArrays
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:54:15.658575+00:00
-- url     : https://prove2.me/theorems/63c7fdf9-35ea-5e75-946c-28e4fff53534
-- title:
--   RectangleTilingsTrimmedCohortArrays

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_2f.hex_62.Def_RectangleTilingsRegularLeadCohortCore
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry

/-! The literal output inventory is unchanged by starting-collar extraction. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

namespace ProjectedArray.PhysicalCohortArrayPattern

/-- Transport an already placed output inventory across a change of input
with the same period charge. The array atoms, their positions and their
heights are definitionally preserved. -/
def withInputCharge {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {U V : Finset (Site 3)} {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}
    (A : PhysicalCohortArrayPattern P M movie U O scale gap front bound)
    (h : finiteRegionCharge (periodPalette M) U = finiteRegionCharge (periodPalette M) V) :
    PhysicalCohortArrayPattern P M movie V O scale gap front bound where
  count := A.count
  count_le := A.count_le
  array := A.array
  height := A.height
  clearance := A.clearance
  separated := A.separated
  positive := A.positive
  periodCharge := A.periodCharge.trans h

/-- A literal cohort uses the same chosen output arrays after any of its
starting G terminals have been trimmed by their selected periodic collars. -/
def trimStartingCollars {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {κ : Type*}
    {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}
    (I : Finset κ) (raw trimmed : κ → Finset (Site 3))
    (A : PhysicalCohortArrayPattern P M movie (I.biUnion raw) O scale gap front bound)
    (hRaw : (I : Set κ).PairwiseDisjoint raw) (hTrim : (I : Set κ).PairwiseDisjoint trimmed)
    (hRead : ∀ t ∈ I, raw t = trimmed t ∨ ∃ C : StartingColumnCollar,
      raw t = C.original.gTerminal ∧ trimmed t = C.remainingG ∧
      (∀ k, (M : ℕ) ∣ C.collarWidth k) ∧
      C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1 ∧
      C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    PhysicalCohortArrayPattern P M movie (I.biUnion trimmed) O scale gap front bound :=
  A.withInputCharge (StartingColumnCollar.family_trimmed_periodCharge_eq M I raw trimmed hRaw hTrim hRead).symm

end ProjectedArray.PhysicalCohortArrayPattern

end ContinuousRectangleTilings


