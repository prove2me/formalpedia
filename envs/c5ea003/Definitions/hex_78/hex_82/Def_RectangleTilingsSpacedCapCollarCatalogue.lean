-- Prove2me | Definitions.hex_78.hex_82.Def_RectangleTilingsSpacedCapCollarCatalogue
-- name    : RectangleTilingsSpacedCapCollarCatalogue
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:02:19.064669+00:00
-- url     : https://prove2.me/theorems/7882dcfe-fe2a-5085-9fb7-62b8a324a771
-- title:
--   RectangleTilingsSpacedCapCollarCatalogue

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_eb.hex_cc.Def_RectangleTilingsCapWideEarlyCutoff
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_5d.hex_b1.Def_RectangleTilingsTwoPeriodicCapAnnulus
import Definitions.hex_01.hex_53.Def_RectangleTilingsSpacedPeriodicEnclosures
import Definitions.hex_14.hex_1b.Def_RectangleTilingsFlexibleLateCapCollar
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar

/-! The positive collar layer has a finite outlet catalogue indexed by
the actual emitting owners and their nonempty literal faces. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar
open scoped Classical

variable {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
  {fixed : Fin 3 → Finset ℤ} {M : ℕ+} {margin spacing budget : ℕ}
  (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)

abbrev SpacedPeriodicEnclosureRoster.CollarKey (emitting : ι → Bool) :=
  Σ p : ↥(I.filter fun q => emitting q = true), ↥(availableFaces (R.outer p.val) (X p.val))

abbrev SpacedPeriodicEnclosureRoster.collarLayer (movie : Fin 4) (start : ℤ) (height : ℕ) :=
  Finset.univ.biUnion (fun p : ↥I =>
    extrudedRegion movie start height ((R.outer p.val).finsetCells \ (X p.val).finsetCells))





end ContinuousRectangleTilings


