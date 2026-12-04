-- Prove2me | Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
-- name    : RectangleTilingsScheduledWaitingInventory
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:46:47.189173+00:00
-- url     : https://prove2.me/theorems/c5a55209-33de-566e-b0c5-65b656ba772e
-- title:
--   RectangleTilingsScheduledWaitingInventory

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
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
import Definitions.hex_fb.hex_26.Def_RectangleTilingsWaitingLaneEnclosures
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_ff.hex_ad.Def_RectangleTilingsWaitingChartOwnership
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift

/-! Exact bounded stationary inventory in any genuine gap of the
physical event schedule. Original physical labels are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

private theorem waiting_mem_box_slice (B : HalfOpenLatticeBox 4) (movie : Fin 4) (x : Site 4) :
    x ∈ B.finsetCells ↔ (B.lower movie ≤ x movie ∧ x movie < B.upper movie) ∧
      movie.removeNth x ∈ (projectedLatticeBox B movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
  · rintro ⟨hm, ht⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact hm
    · exact ht k

/-- Exact clipping of the full original physical union, including the
inactive source labels, to a stationary interval. -/
theorem stationaryMovieInterval_reserve_exact {ι : Type}
    (ambient : HalfOpenLatticeBox 4) (I J : Finset ι) (hole : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (lo : ℤ) (length : ℕ)
    (hJ : J ⊆ I) (hNest : ∀ p ∈ I, (hole p).IsNestedIn ambient)
    (hFixed : ∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
      (((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ J)) :
    extrudedRegion movie lo length
      (J.biUnion fun p => (projectedLatticeBox (hole p) movie).finsetCells) =
      (I.biUnion fun p => (hole p).finsetCells) ∩
        extrudedRegion movie lo length (projectedLatticeBox ambient movie).finsetCells := by
  ext x
  simp only [mem_extrudedRegion, Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · rintro ⟨hl, hu, p, hp, hx⟩
    have hTime := (hFixed p (hJ hp) (x movie) hl hu).mpr hp
    have hBase : movie.removeNth x ∈ (projectedLatticeBox ambient movie).finsetCells := by
      apply ((projectedLatticeBox ambient movie).mem_finsetCells_iff _).mpr
      intro j
      have hn := hNest p (hJ hp) (movie.succAbove j)
      have hh := ((projectedLatticeBox (hole p) movie).mem_finsetCells_iff _).mp hx j
      exact ⟨hn.1.trans hh.1, hh.2.trans_le hn.2.2⟩
    exact ⟨⟨p, hJ hp, (waiting_mem_box_slice (hole p) movie x).mpr ⟨hTime, hx⟩⟩, hl, hu, hBase⟩
  · rintro ⟨⟨p, hp, hx⟩, hl, hu, _⟩
    obtain ⟨hTime, hx⟩ := (waiting_mem_box_slice (hole p) movie x).mp hx
    exact ⟨hl, hu, p, (hFixed p hp (x movie) hl hu).mp hTime, hx⟩

structure ScheduledWaitingInventory {ι : Type} (P : Finset (Box 4))
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (minimum bound gap : ℕ) (kind : ι → DirectionalHoleKind movie)
    (lo : ℤ) (length : ℕ) where
  active : Finset ι
  subset : active ⊆ I
  count_le : active.card ≤ I.card
  nonrun : ∀ p ∈ active, (kind p).isBaseRun = false
  active_iff : ∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
    (((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ active)
  nested : ∀ p ∈ active, (projectedLatticeBox (hole p) movie).IsNestedIn (projectedLatticeBox ambient movie)
  width : ∀ p ∈ active, ∀ j, (minimum : ℤ) ≤
    (projectedLatticeBox (hole p) movie).upper j - (projectedLatticeBox (hole p) movie).lower j ∧
    (projectedLatticeBox (hole p) movie).upper j - (projectedLatticeBox (hole p) movie).lower j ≤ (bound : ℤ)
  lower : ∀ p ∈ active, ∀ j,
    (projectedLatticeBox (hole p) movie).lower j = (projectedLatticeBox ambient movie).lower j ∨
      (gap : ℤ) ≤ (projectedLatticeBox (hole p) movie).lower j - (projectedLatticeBox ambient movie).lower j
  upper : ∀ p ∈ active, ∀ j,
    (projectedLatticeBox (hole p) movie).upper j = (projectedLatticeBox ambient movie).upper j ∨
      (gap : ℤ) ≤ (projectedLatticeBox ambient movie).upper j - (projectedLatticeBox (hole p) movie).upper j
  separated : (active : Set ι).Pairwise fun p q =>
    (projectedLatticeBox (hole p) movie).SeparatedBy (projectedLatticeBox (hole q) movie) (gap : ℤ)
  reserve_readback : extrudedRegion movie lo length
    (active.biUnion fun p => (projectedLatticeBox (hole p) movie).finsetCells) =
    (I.biUnion fun p => (hole p).finsetCells) ∩
      extrudedRegion movie lo length (projectedLatticeBox ambient movie).finsetCells
  residual_readback : extrudedRegion movie lo length
    ((projectedLatticeBox ambient movie).finsetCells \
      active.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells)) =
    (ambient.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) ∩
      extrudedRegion movie lo length (projectedLatticeBox ambient movie).finsetCells
  projected_neutral : finiteRegionCharge (deleteAxisPalette P movie)
    ((projectedLatticeBox ambient movie).finsetCells \
      active.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells)) = 0



end ContinuousRectangleTilings


