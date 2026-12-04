-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.exists_uniform_constructedMixedWaiting_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:15:11.876033+00:00
-- url     : https://prove2.me/submissions/0632c3f6-8595-4e99-82f6-db5314b821b4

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_ff.hex_ad.Def_RectangleTilingsWaitingChartOwnership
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
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Theorems.hex_a6.hex_2f.Thm_ContinuousRectangleTilings_exists_waitingChart_with_owned_rooms
import Theorems.hex_35.hex_2e.Thm_ContinuousRectangleTilings_exists_nativeRoomGeometry
import Theorems.hex_17.hex_3f.Thm_ContinuousRectangleTilings_ProjectedArray_exists_uniform_mixedStationaryWaiting_four

/-! Regular enclosures with explicit expansion, for unbounded rods. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings





theorem controlled_enclosures_separated {d : ℕ} (R S E F : HalfOpenLatticeBox d) (C gap : ℤ)
    (hE : ∀ j, E.upper j - R.upper j ≤ 3 * C ∧ R.lower j - E.lower j ≤ 3 * C)
    (hF : ∀ j, F.upper j - S.upper j ≤ 3 * C ∧ S.lower j - F.lower j ≤ 3 * C)
    (hSep : R.SeparatedBy S (6 * C + gap)) : E.SeparatedBy F gap := by
  obtain ⟨j, hs | hs⟩ := hSep
  · exact ⟨j, Or.inl (by have he := hE j; have hf := hF j; omega)⟩
  · exact ⟨j, Or.inr (by have he := hE j; have hf := hF j; omega)⟩



end ContinuousRectangleTilings

end

/-! Internal physical holes inherit legal chart clearance from selected rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.closedFace_of_ambient {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) (ambient : HalfOpenLatticeBox 3)
    (hInside : region ⊆ ambient.finsetCells) (v : Fin A.count) (axis : Fin 3) (upper : Bool)
    (hFace : if upper then (A.cell v).upper axis = ambient.upper axis
      else (A.cell v).lower axis = ambient.lower axis) : A.closedFace v axis upper := by
  intro w _
  have hPos (j : Fin 3) : (A.cell w).lower j < (A.cell w).upper j := by have hh := A.width w j; omega
  have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos ((A.cell_subset w).trans hInside) axis
  have hp := hPos axis
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace ⊢ <;> intro he <;> omega

theorem ExteriorFatChart.holeClear_of_ambient_margins {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) (ambient : HalfOpenLatticeBox 3)
    (hInside : region ⊆ ambient.finsetCells) (clearance : ℕ) (v : Fin A.count) (H : HalfOpenLatticeBox 3)
    (hLower : ∀ j, (H.lower j = (A.cell v).lower j ∧ (A.cell v).lower j = ambient.lower j) ∨
      (clearance : ℤ) ≤ H.lower j - (A.cell v).lower j)
    (hUpper : ∀ j, (H.upper j = (A.cell v).upper j ∧ (A.cell v).upper j = ambient.upper j) ∨
      (clearance : ℤ) ≤ (A.cell v).upper j - H.upper j) : A.HoleClear clearance v H := by
  intro j
  constructor
  · rcases hLower j with ⟨he, hB⟩ | hg
    · exact Or.inl ⟨he, A.closedFace_of_ambient hFat ambient hInside v j false hB⟩
    · exact Or.inr hg
  · rcases hUpper j with ⟨he, hB⟩ | hg
    · exact Or.inl ⟨he, A.closedFace_of_ambient hFat ambient hInside v j true hB⟩
    · exact Or.inr hg

/-- The original physical holes, with all endpoints unchanged, are legal
old holes in their retained native cells. Literal outer contact uses a
proved closed face; every internal side keeps the selected room margin. -/
theorem NativeRoomGeometry.holeClear_in_markedChart {κ : Type} {C bound : ℕ}
    {ambient : HalfOpenLatticeBox 3} {port room : κ → HalfOpenLatticeBox 3}
    (G : NativeRoomGeometry C bound ambient port room)
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region) (hFat : 0 < fat)
    (hInside : region ⊆ ambient.finsetCells) (mark : κ → Fin A.count)
    (hCell : ∀ i, A.cell (mark i) = room i) (clearance : ℕ) (hClearance : clearance ≤ C) :
    ∀ i, A.HoleClear clearance (mark i) (port i) := by
  intro i
  apply A.holeClear_of_ambient_margins hFat ambient hInside clearance (mark i) (port i)
  · intro j
    rw [hCell i]
    exact (G.lowerPort i j).imp id (fun h => (Int.ofNat_le.mpr hClearance).trans h)
  · intro j
    rw [hCell i]
    exact (G.upperPort i j).imp id (fun h => (Int.ofNat_le.mpr hClearance).trans h)



end ContinuousRectangleTilings

end

/-! Construct actual retained owner cells for bounded waiting obstacles,
while arbitrarily long separated lane enclosures remain removed. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior



theorem waitingExteriorCount_mono {a b c e : ℕ} (hab : a ≤ b) (hce : c ≤ e) :
    waitingExteriorCount a c ≤ waitingExteriorCount b e := by
  unfold waitingExteriorCount
  gcongr



theorem waitingRoomScale_bounds (native lanes fat clearance : ℕ) :
    0 < waitingRoomScale native lanes fat clearance ∧
      27 * fat < waitingRoomScale native lanes fat clearance ∧
      waitingExteriorCount native lanes * fat < waitingRoomScale native lanes fat clearance ∧
      clearance ≤ waitingRoomScale native lanes fat clearance := by
  unfold waitingRoomScale
  omega









/-- Starting with literal bounded raw boxes, select regular enclosing
rooms, construct their actual lane-complement chart, and derive exact
owner clearance. Only genuine ambient contacts can use closed faces.
The lane lengths have no upper bound. -/
theorem exists_waitingChart_owners_of_raw_boxes {V ι : Type} [Fintype V]
    (fat clearance C bound : ℕ) (hFat : 0 < fat) (hC : 0 < C)
    (hGrid : 27 * fat < C)
    (B : HalfOpenLatticeBox 3) (port : V → HalfOpenLatticeBox 3)
    (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
    (hWideLanes : waitingExteriorCount (Fintype.card V) I.card * fat < C)
    (hClearance : clearance ≤ C)
    (hB : ∀ j, ((bound + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper j - B.lower j)
    (hPortNest : ∀ v, (port v).IsNestedIn B)
    (hPortPos : ∀ v j, (port v).lower j < (port v).upper j)
    (hPortBound : ∀ v j, (port v).upper j - (port v).lower j ≤ (bound : ℤ))
    (hPortLower : ∀ v j, (port v).lower j = B.lower j ∨ (C : ℤ) ≤ (port v).lower j - B.lower j)
    (hPortUpper : ∀ v j, (port v).upper j = B.upper j ∨ (C : ℤ) ≤ B.upper j - (port v).upper j)
    (hPortPair : Pairwise fun v w => (port v).SeparatedBy (port w) (6 * (C : ℤ) + 1))
    (hNest : ∀ r ∈ I, (R r).IsNestedIn B)
    (hInner : ∀ r ∈ I, ∀ j, (C : ℤ) ≤ (R r).upper j - (R r).lower j)
    (hNonspan : ∀ r ∈ I, NonspanningTwo B (R r))
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j)
    (hPair : (I : Set ι).Pairwise fun r t => (R r).SeparatedBy (R t) (6 * (C : ℤ) + 1))
    (hClear : ∀ r ∈ I, ∀ v, (R r).SeparatedBy (port v) (6 * (C : ℤ) + 1)) :
    ∃ (room : V → HalfOpenLatticeBox 3), NativeRoomGeometry C bound B port room ∧
      ∃ A : ExteriorFatChart fat (B.finsetCells \ I.biUnion fun r => (R r).finsetCells),
        A.count ≤ waitingExteriorCount (Fintype.card V) I.card + Fintype.card V ∧
        ∃ owner : V → Fin A.count, Function.Injective owner ∧
          (∀ v, A.cell (owner v) = room v) ∧
          (∀ v, (port v).IsNestedIn (A.cell (owner v))) ∧
          (∀ v, A.HoleClear clearance (owner v) (port v)) := by
  classical
  obtain ⟨room, G⟩ := exists_nativeRoomGeometry C bound hC B port
    (fun j => by have h := hB j; push_cast at h ⊢; omega)
    hPortNest hPortPos hPortBound hPortLower hPortUpper
  have hWPair : Pairwise fun v w => (room v).SeparatedBy (room w) 1 := by
    intro v w hne
    exact controlled_enclosures_separated (port v) (port w) (room v) (room w) C 1
      (G.expansion v) (G.expansion w) (hPortPair hne)
  have hRWC (r : ι) (hr : r ∈ I) (v : V) :
      (R r).SeparatedBy (room v) (3 * (C : ℤ) + 1) := by
    obtain ⟨j, hs | hs⟩ := hClear r hr v
    · exact ⟨j, Or.inl (by have h := G.expansion v j; omega)⟩
    · exact ⟨j, Or.inr (by have h := G.expansion v j; omega)⟩
  obtain ⟨A, hCount, owner, hInj, hCell⟩ := exists_waitingChart_with_owned_rooms fat C
    hFat hC hGrid B room I R hWideLanes
    (fun j => by have h := hB j; push_cast at h; omega)
    G.endpoints G.inside (fun v j => (G.width v j).1)
    (fun v j => by have h := hB j; have hw := (G.width v j).2; push_cast at h hw; omega)
    hWPair hNest hInner hNonspan hLower hUpper hPair hRWC
  exact ⟨room, G, A, hCount, owner, hInj, hCell,
    (fun v => by rw [hCell v]; exact G.contains v),
    G.holeClear_in_markedChart A (Int.natCast_pos.mpr hFat) Finset.sdiff_subset owner hCell clearance hClearance⟩

end ContinuousRectangleTilings

end

/-! Positive waiting with chart ownership constructed from actual boxes
and the literal fixed array boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical
open ProjectedRodExterior

variable {P : Finset (Box 4)}

/-- Select all numerical room thresholds before positions, and construct
the actual chart and every owner from the bounded physical/array boxes.
The stage keeps the original array keys at both boundaries. The parked
lanes may have arbitrarily long normal sides. -/
theorem exists_uniform_constructedMixedWaiting_four_p2mProof_b9432d302a5b (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ nativeCount laneCount oldBound : ℕ,
    ∃ C : ℕ, 0 < C ∧
    ∀ {ι κ : Type} (B : HalfOpenLatticeBox 3) (I : Finset ι)
      (physicalBox : ι → HalfOpenLatticeBox 3) (J : Finset κ)
      (lane : κ → PeriodicMovieClip M movie) (scale : ℕ) (A : ArrayBoundary P movie scale),
    let physical := I.biUnion fun p => (physicalBox p).finsetCells
    let lanes := J.biUnion fun q => (lane q).footprint.finsetCells
    let index := I.disjSum A.carriers
    let box := Sum.elim physicalBox (fun p => arrayFootprint movie (A.atom p) scale)
    I.card + A.carriers.card ≤ nativeCount → J.card ≤ laneCount →
    (∀ j, ((oldBound + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    (∀ p ∈ index, (box p).IsNestedIn B) →
    (∀ p ∈ index, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ index, ∀ j, (box p).lower j = B.lower j ∨ (C : ℤ) ≤ (box p).lower j - B.lower j) →
    (∀ p ∈ index, ∀ j, (box p).upper j = B.upper j ∨ (C : ℤ) ≤ B.upper j - (box p).upper j) →
    ((index : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q =>
      (box p).SeparatedBy (box q) (6 * (C : ℤ) + 1)) →
    (∀ q ∈ J, (lane q).footprint.IsNestedIn B) →
    (∀ q ∈ J, ∀ j, (C : ℤ) ≤ (lane q).footprint.upper j - (lane q).footprint.lower j) →
    (∀ q ∈ J, NonspanningTwo B (lane q).footprint) →
    (∀ q ∈ J, ∀ j, (lane q).footprint.lower j = B.lower j ∨
      4 * (C : ℤ) ≤ (lane q).footprint.lower j - B.lower j) →
    (∀ q ∈ J, ∀ j, (lane q).footprint.upper j = B.upper j ∨
      4 * (C : ℤ) ≤ B.upper j - (lane q).footprint.upper j) →
    ((J : Set κ).Pairwise fun q r => (lane q).footprint.SeparatedBy (lane r).footprint (6 * (C : ℤ) + 1)) →
    (∀ q ∈ J, ∀ p ∈ index, (lane q).footprint.SeparatedBy (box p) (6 * (C : ℤ) + 1)) →
    finiteRegionCharge (deleteAxisPalette P movie) (B.finsetCells \ physical) = 0 →
    ∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height → (∀ p ∈ A.carriers, A.height p ≤ height) →
      PositiveArrayStage B.finsetCells A A
        (extrudedRegion movie start height (physical ∪ lanes)) start height := by
  obtain ⟨D, hD, fill⟩ := exists_uniform_mixedStationaryWaiting_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMinimum, fun nativeCount laneCount oldBound => ?_⟩
  let N := waitingExteriorCount nativeCount laneCount + nativeCount
  obtain ⟨fat, clearance, hFat, hClearance, fill⟩ := fill N nativeCount oldBound
  let C := waitingRoomScale nativeCount laneCount fat clearance
  have hCB := waitingRoomScale_bounds nativeCount laneCount fat clearance
  refine ⟨C, hCB.1, ?_⟩
  intro ι κ B I physicalBox J lane scale A physical lanes index box hCount hJ hB hNest hWidth
    hLower hUpper hSep hLaneNest hLaneWidth hLaneNonspan hLaneLower hLaneUpper hLaneSep hLaneClear
    hZero start height hPeriod hHeights
  let native : Type := ↥index
  let port (p : native) := box p.val
  have hNC : Fintype.card native ≤ nativeCount := by
    simpa only [native, Fintype.card_coe, index, Finset.card_disjSum] using hCount
  have hCountBound : waitingExteriorCount (Fintype.card native) J.card ≤
      waitingExteriorCount nativeCount laneCount := waitingExteriorCount_mono hNC hJ
  have hRoomWide : waitingExteriorCount (Fintype.card native) J.card * fat < C :=
    (Nat.mul_le_mul_right fat hCountBound).trans_lt hCB.2.2.1
  obtain ⟨room, G, chart, hChartCount, selectedOwner, _, hCell, hOwnerNest, hOwnerClear⟩ :=
    exists_waitingChart_owners_of_raw_boxes fat clearance C oldBound hFat hCB.1 hCB.2.1
      B port J (fun q => (lane q).footprint) hRoomWide hCB.2.2.2 hB
      (fun p => hNest p.val p.property)
      (fun p j => by
        change (box p.val).lower j < (box p.val).upper j
        have h := (hWidth p.val p.property j).1
        have hm : (0 : ℤ) < minimum := Int.natCast_pos.mpr hMinimum
        omega)
      (fun p j => (hWidth p.val p.property j).2)
      (fun p j => hLower p.val p.property j) (fun p j => hUpper p.val p.property j)
      (fun p q hpq => hSep p.property q.property (fun he => hpq (Subtype.ext he)))
      hLaneNest hLaneWidth hLaneNonspan hLaneLower hLaneUpper hLaneSep
      (fun q hq p => hLaneClear q hq p.val p.property)
  let totalOwner (p : ι ⊕ ArrayCarrier P) : Fin chart.count :=
    if hp : p ∈ index then selectedOwner ⟨p, hp⟩ else chart.root
  let physicalOwner (p : ι) := totalOwner (Sum.inl p)
  let arrayOwner (p : ArrayCarrier P) := totalOwner (Sum.inr p)
  have hOwnerEq (p : ι ⊕ ArrayCarrier P) (hp : p ∈ index) :
      Sum.elim physicalOwner arrayOwner p = selectedOwner ⟨p, hp⟩ := by
    cases p <;> simp only [physicalOwner, arrayOwner, Sum.elim_inl, Sum.elim_inr,
      totalOwner, dif_pos hp]
  have hChartN : chart.count ≤ N := hChartCount.trans (Nat.add_le_add hCountBound hNC)
  apply fill B.finsetCells I physicalBox J lane scale A chart physicalOwner arrayOwner
    hChartN hCount (fun q hq => (hLaneNest q hq).finsetCells_subset)
    (fun q hq r hr hqr => (hLaneSep hq hr hqr).disjoint_finsetCells (by omega))
    (fun p hp => by rw [hOwnerEq p hp]; exact hOwnerNest ⟨p, hp⟩)
    hWidth
    (fun p hp => by rw [hOwnerEq p hp]; exact hOwnerClear ⟨p, hp⟩)
    (fun p hp q hq hpq => ?_) hZero start height hPeriod hHeights
  change (box p).SeparatedBy (box q) (clearance : ℤ)
  obtain ⟨j, hs | hs⟩ := hSep hp hq hpq
  · exact ⟨j, Or.inl (by
      have hc' : (clearance : ℤ) ≤ C := Int.ofNat_le.mpr hCB.2.2.2
      omega)⟩
  · exact ⟨j, Or.inr (by
      have hc' : (clearance : ℤ) ≤ C := Int.ofNat_le.mpr hCB.2.2.2
      omega)⟩

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.exists_uniform_constructedMixedWaiting_four_p2mProof_b9432d302a5b := @ContinuousRectangleTilings.ProjectedArray.exists_uniform_constructedMixedWaiting_four_p2mProof_b9432d302a5b
