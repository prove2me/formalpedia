-- Prove2me | Definitions.hex_82.hex_bf.Def_RectangleTilingsJointNativeOwnerReceivers
-- name    : RectangleTilingsJointNativeOwnerReceivers
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:00:45.777484+00:00
-- url     : https://prove2.me/theorems/82bfe8ef-c402-5b4f-9053-d0fee6c33d95
-- title:
--   RectangleTilingsJointNativeOwnerReceivers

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_a3.hex_d6.Def_RectangleTilingsStartingStreamEnclosure
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_0a.hex_fa.Def_RectangleTilingsStartingNativeOwnerNode
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! Choose one compatible family of actual ordinary and starting native outlets. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 20000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags RectilinearNetworkSkeleton

/-- A selected rounded node and its positive outlet in the actual projected palette. -/
structure NativeOwnerReceiver (Q : Finset (Box 3)) (M a K gap height T mesh outerDepth : ℕ)
    (anchor : Site 3) (side : Fin 3 → Bool) (guard : HalfOpenLatticeBox 3) where
  lo : Site 3
  hi : Site 3
  cut : ℤ
  omitted : Finset (Site 3)
  site : ProjectedReceiverSite Q M a K gap height (openCornerBox anchor side lo hi) omitted
  axis_eq : site.axis = 2
  side_eq : site.side = side 2
  nested : (openCornerBox anchor side lo hi).IsNestedIn guard
  far_nested : (nativeFarReceiver (openCornerBox anchor side lo hi) (side 2) outerDepth).IsNestedIn guard
  high_grid : ∀ j, (mesh : ℤ) ∣ physicalChartCut anchor side j (hi j)
  low_grid : ∀ j, lo j = openCornerAmbientLo anchor side guard j ∨
    (mesh : ℤ) ∣ physicalChartCut anchor side j (lo j)
  lo_nonpos : ∀ j, lo j ≤ 0
  cut_grid : (T : ℤ) ∣ cut
  cut_inside : (openCornerBox anchor side lo hi).lower 2 < cut ∧ cut < (openCornerBox anchor side lo hi).upper 2

namespace NativeOwnerReceiver

variable {Q : Finset (Box 3)} {M a K N gap height T mesh outerDepth : ℕ}
  {anchor : Site 3} {side : Fin 3 → Bool} {guard : HalfOpenLatticeBox 3}

def box (R : NativeOwnerReceiver Q M a K gap height T mesh outerDepth anchor side guard) :
    HalfOpenLatticeBox 3 := openCornerBox anchor side R.lo R.hi

def widen (R : NativeOwnerReceiver Q M a K gap height T mesh outerDepth anchor side guard) (h : K ≤ N) :
    NativeOwnerReceiver Q M a N gap height T mesh outerDepth anchor side guard where
  lo := R.lo
  hi := R.hi
  cut := R.cut
  omitted := R.omitted
  site := R.site.widenCount h
  axis_eq := R.axis_eq
  side_eq := R.side_eq
  nested := R.nested
  far_nested := R.far_nested
  high_grid := R.high_grid
  low_grid := R.low_grid
  lo_nonpos := R.lo_nonpos
  cut_grid := R.cut_grid
  cut_inside := R.cut_inside

end NativeOwnerReceiver











end ContinuousRectangleTilings


