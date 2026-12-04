-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead.machineOutput_of_positiveOutward
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:19:06.168036+00:00
-- url     : https://prove2.me/submissions/05978e63-c676-406e-9b6a-40391ba9a31b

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_ea.hex_51.Def_RectangleTilingsProtectedFinalArrayCapStage
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_2d.hex_49.Def_RectangleTilingsCapLookaheadExtent
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_4b.hex_29.Def_RectangleTilingsScheduledEventEndpointRooms
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_60.hex_07.Def_RectangleTilingsCohortHoldingRooms
import Definitions.hex_5c.hex_9a.Def_RectangleTilingsCountedCapRoom
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_5e.hex_8f.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayBoundary_reflect_preparedCollaredCap

/-! Exact cap arrays chosen in a prescribed endpoint room. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}



/-- Inner room clearance becomes the same literal clearance in any
containing endpoint strip, without moving a carrier anchor. -/
theorem arrayFootprint_margin_mono {movie : Fin 4} {scale gap : ℕ} {O Q : HalfOpenLatticeBox 3}
    (a : Atom P) (hO : O.IsNestedIn Q)
    (hMargin : ∀ j, O.lower j + (gap : ℤ) ≤ (arrayFootprint movie a scale).lower j ∧
      (arrayFootprint movie a scale).upper j + (gap : ℤ) ≤ O.upper j) :
    ∀ j, Q.lower j + (gap : ℤ) ≤ (arrayFootprint movie a scale).lower j ∧
      (arrayFootprint movie a scale).upper j + (gap : ℤ) ≤ Q.upper j := by
  intro j
  have ho := hO j
  have hm := hMargin j
  omega





namespace ArrayBoundary



/-- A uniform cap-output residue fits its birth row and column zero in
one shared packing cell; the individual original-tile anchors are kept. -/
theorem outputRoomSlots_of_room {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (A : ArrayBoundary P movie scale) (B O : HalfOpenLatticeBox 3) (width gap residue : ℕ)
    (hHeight : ∀ p ∈ A.carriers, A.height p % (M : ℕ) = residue)
    (hRow : O.IsNestedIn (arrayGridStrip B 0 width (residue + 1)))
    (hCol : O.IsNestedIn (arrayGridStrip B 1 width 0))
    (hMargin : ∀ p ∈ A.carriers, ∀ j,
      O.lower j + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower j ∧
        (arrayFootprint movie (A.atom p) scale).upper j + (gap : ℤ) ≤ O.upper j) :
    A.OutputRoomSlots M B width gap := by
  intro p hp j G hG
  rcases hG with rfl | rfl
  · rw [hHeight p hp]
    exact arrayFootprint_margin_mono (A.atom p) hRow (hMargin p hp) j
  · exact arrayFootprint_margin_mono (A.atom p) hCol (hMargin p hp) j

end ArrayBoundary

end ContinuousRectangleTilings.ProjectedArray

end

/-! A cap's actual ports clear both kinds of native event workspace. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ} {face : ℤ}
  {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}

theorem footprint_positive (S : LiteralMoviePorts M movie face upper bound forward U)
    (p : Fin S.count) (j : Fin 3) : (S.footprint p).lower j < (S.footprint p).upper j := by
  change (S.box p).lower (movie.succAbove j) < (S.box p).upper (movie.succAbove j)
  by_cases he : movie.succAbove j = S.normal p
  · rw [he]
    exact S.normal_pos p
  · exact sub_pos.mp (S.transverse p (movie.succAbove j) he).1

theorem footprint_nested_of_subset_slab (S : LiteralMoviePorts M movie face upper bound forward U)
    (base : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ)
    (hU : U ⊆ extrudedRegion movie start height base.finsetCells) (p : Fin S.count) :
    (S.footprint p).IsNestedIn base := by
  apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (S.footprint_positive p)
  intro v hv
  have hCell := (S.footprint_mem_iff p v).mp hv
  have hInside : (movie.insertNth (nearMovieLevel face forward) v : Site 4) ∈ U := by
    rw [← S.cover]
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hCell⟩
  simpa only [Fin.removeNth_insertNth] using ((mem_extrudedRegion _ _ _ _ _).mp (hU hInside)).2.2

/-- Temporary guard enclosures have zero outlets in the enlarged cap.
The exact stage supplies the nesting needed for the guarded separation. -/
theorem clear_capLookahead_of_stage {A F G E : HalfOpenLatticeBox 3}
    (S : LiteralMoviePorts M movie face upper bound forward U)
    {start : ℤ} {height width margin reach : ℕ}
    {input output : ArrayBoundary P movie scale} {physical : Finset (Site 4)}
    (stage : PositiveArrayStage A.finsetCells input output (physical ∪ U) start height)
    (extent : CapLookaheadExtent M A F G E width margin reach)
    (hPorts : ∀ p, (S.footprint p).SeparatedBy E 0) :
    ∀ p, (S.footprint p).SeparatedBy G (width : ℤ) := by
  intro p
  have hSub : U ⊆ extrudedRegion movie start height A.finsetCells :=
    Finset.subset_union_right.trans stage.reserveSubset
  exact extent.guardClear (S.footprint p) (S.footprint_nested_of_subset_slab A start height hSub p)
    (S.footprint_positive p) (hPorts p)



end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

/-! Add literal periodic lookahead reserves to the actual upper cap.
The neighboring regular guard is kept complete, and a run uses its
actual orientation-independent reserve. The physical omitted set stays
exactly the realized cap omission; the added collars have zero ports.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}



namespace UpperCapLookahead

variable {X : UpperCapCollars W pad coarse capWidth radius space} {R : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {width reach : ℕ}
  (Y : UpperCapLookahead X R regularGuard width reach)









theorem exact_clip :
    extrudedRegion movie (A.upper movie - (top : ℤ)) top
      (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) =
    W.wrappedPhysical ∩ extrudedRegion movie (A.upper movie - (top : ℤ)) top
      (projectedLatticeBox A movie).finsetCells := by
  rw [show (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) = _ from Y.physical_exact]
  exact X.exact_clip

theorem stage_readback {scale : ℕ} (input output : ArrayBoundary P movie scale)
    (ports : Finset (Site 4))
    (hStage : PositiveArrayStage (projectedLatticeBox A movie).finsetCells input output
      (extrudedRegion movie (A.upper movie - (top : ℤ)) top
        (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) ∪ ports)
      (A.upper movie - (top : ℤ)) top) :
    PositiveArrayStage (projectedLatticeBox A movie).finsetCells input output
      ((W.wrappedPhysical ∩ extrudedRegion movie (A.upper movie - (top : ℤ)) top
        (projectedLatticeBox A movie).finsetCells) ∪ ports) (A.upper movie - (top : ℤ)) top := by
  rw [Y.exact_clip] at hStage
  exact hStage

theorem ports_clear_guard {scale upper bound : ℕ} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie (A.upper movie - (top : ℤ)) upper bound false U)
    {input output : ArrayBoundary P movie scale} {physical : Finset (Site 4)}
    (hStage : PositiveArrayStage (projectedLatticeBox A movie).finsetCells input output
      (physical ∪ U) (A.upper movie - (top : ℤ)) top)
    (hAvoid : ∀ p (q : ↥Y.owners), (Y.chart.collars q).count = 0 →
      (T.footprint p).SeparatedBy (Y.chart.outer q.val) 0) :
    ∀ p, ∀ q ∈ capLookaheadInventory I A B movie R.crossing true,
      (T.footprint p).SeparatedBy (Y.guard q) (width : ℤ) := by
  intro p q hq
  apply T.clear_capLookahead_of_stage hStage (Y.extent q hq)
  intro t
  have h := hAvoid t ⟨.inr q, Finset.inr_mem_disjSum.mpr hq⟩ (Y.no_outlets q hq)
  rw [Y.lookahead_outer q] at h
  exact h

end UpperCapLookahead
end ScheduledMovieRealization







end ContinuousRectangleTilings

end

/-! Read any exact positive outward cap tiling back as the scheduled
inward cap without changing its array or source family. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {T : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}

/-- The new outward construction may use a different positive cap chart.
The resulting inward world still uses the original wrapped physical
inventory, endpoint grid, and actual arrays. -/
theorem machineOutput_of_positiveOutward_p2mProof_6274fdfabb6c
    (Y : UpperCapLookahead X T regularGuard lookWidth lookReach)
    {events side width depth margin outerMargin reserveGap : ℕ}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap)
    {scale aperture arrayGap arrayBound portBound far : ℕ} {guard : ℤ} (D : ArrayBoundary P movie scale)
    {outward : Finset (Site 4)}
    (ports : LiteralMoviePorts M movie (A.upper movie - (top : ℤ) + (top : ℤ))
      (aperture + (M : ℕ)) portBound true outward) :
    let base := projectedLatticeBox A movie
    let physical := Y.owners.biUnion fun q => (Y.footprint q).finsetCells
    let start := A.upper movie - (top : ℤ)
    let tag := upperCapEndpointTag M events top
    let n := Fintype.card (MovieEndpointTag M events)
    let e := (Fintype.equivFin (MovieEndpointTag M events)).symm
    let row := movieEndpointRow ∘ e
    let col := movieEndpointColumn ∘ e
    0 < side → D.carriers.card ≤ arrayBound →
    (∀ p ∈ D.carriers, D.height p = top) →
    (∀ p ∈ D.carriers, (arrayFootprint movie (D.atom p) scale).IsNestedIn (G.room tag)) →
    (∀ p ∈ D.carriers, ∀ j, (G.room tag).lower j + (arrayGap : ℤ) ≤ (arrayFootprint movie (D.atom p) scale).lower j ∧
      (arrayFootprint movie (D.atom p) scale).upper j + (arrayGap : ℤ) ≤ (G.room tag).upper j) →
    D.footprintSupport ⊆ base.finsetCells → physical ⊆ base.finsetCells →
    Disjoint D.footprintSupport physical →
    (∀ p j, j ≠ ports.normal p → (aperture : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j) →
    Pairwise (fun p q => (ports.footprint p).SeparatedBy (ports.footprint q) guard) →
    (∀ p q, q ∈ W.upperCapOwners →
      (ports.footprint p).SeparatedBy (projectedLatticeBox (W.physicalBox (Sum.elim id id q)) movie) space) →
    (∀ p (q : ↥Y.owners), (Y.chart.collars q).count = 0 →
      (ports.footprint p).SeparatedBy (Y.chart.outer q.val) 0) →
    (∀ p j, movie.succAbove j ≠ ports.normal p →
      base.lower j + guard ≤ (ports.footprint p).lower j ∧ (ports.footprint p).upper j + guard ≤ base.upper j) →
    (∀ p j, movie.succAbove j = ports.normal p →
      (ports.footprint p).NormalWallMargins base j pad ∧
      (pad : ℤ) ≤ (ports.footprint p).upper j - (ports.footprint p).lower j ∧
      ((far : ℤ) ≤ (ports.footprint p).lower j - base.lower j ∨ (far : ℤ) ≤ base.upper j - (ports.footprint p).upper j)) →
    pad ≤ far →
    outward ⊆ extrudedRegion movie start top (base.finsetCells \ (physical ∪ D.footprintSupport)) →
    FiniteRegionTiling P (extrudedRegion movie start top (base.finsetCells \ (physical ∪ D.footprintSupport)) \ outward) →
    ∃ Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard obstacle J
      ((M : ℕ) + 1) ((M : ℕ) + 1) width depth side margin arrayGap reserveGap n row col,
      Z.machine = G.machine ∧ Z.array = D ∧
      (∀ p, let b := Z.ports.orientedParkingClip p
        (far : ℤ) ≤ b.footprint.lower b.normal - base.lower b.normal ∨
        (far : ℤ) ≤ base.upper b.normal - b.footprint.upper b.normal) ∧
      ∃ key : Fin Z.ports.count ≃ Fin ports.count, ∀ p,
        Z.ports.footprint p = ports.footprint (key p) ∧ Z.ports.normal p = ports.normal (key p) ∧
        ∀ j, (Z.ports.box p).upper j - (Z.ports.box p).lower j =
          (ports.box (key p)).upper j - (ports.box (key p)).lower j := by
  intro base physical start tag n e row col hSide hCount hHeight hArrayNest hArrayInsets hArrays hPhysical hDis
    hWidths hPair hOwners hAvoid hTransverse hNormal hPadFar hSub hTile
  obtain ⟨out, key, hKey, hStage⟩ := D.reflect_preparedCollaredCap base.finsetCells physical
    start top (aperture + (M : ℕ)) portBound outward ports hHeight hArrays hPhysical hDis hSub hTile
  let room := G.room tag
  have hRPos (j : Fin 3) : room.lower j < room.upper j :=
    lt_of_sub_pos ((G.roomWidth tag j).symm ▸ Int.natCast_pos.mpr hSide)
  have hFits (j : Fin 3) (C : HalfOpenLatticeBox 3)
      (h : C = arrayGridStrip G.machine 0 width (movieEndpointRow tag).val ∨
        C = arrayGridStrip G.machine 1 width (movieEndpointColumn tag).val) :
      C.lower j ≤ room.lower j ∧ room.lower j ≤ room.upper j ∧ room.upper j ≤ C.upper j := by
    obtain ⟨hl, hu⟩ := G.strips tag j C h
    change _ ≤ room.lower j at hl
    change room.upper j + _ ≤ _ at hu
    have hm := Int.natCast_nonneg margin
    exact ⟨by omega, (hRPos j).le, by omega⟩
  have hR : room.IsNestedIn (arrayGridStrip G.machine 0 width (top % (M : ℕ) + 1)) :=
    fun j => hFits j _ (Or.inl rfl)
  have hL : room.IsNestedIn (arrayGridStrip G.machine 1 width 0) :=
    fun j => hFits j _ (Or.inr rfl)
  have hSlots : D.OutputRoomSlots M G.machine width arrayGap :=
    D.outputRoomSlots_of_room M G.machine room width arrayGap (top % (M : ℕ))
      (fun p hp => congrArg (fun u => u % (M : ℕ)) (hHeight p hp)) hR hL hArrayInsets
  have hAvoid' (p : Fin out.count) (q : ↥Y.owners) (hZero : (Y.chart.collars q).count = 0) :
      (out.footprint p).SeparatedBy (Y.chart.outer q.val) 0 := by
    rw [(hKey p).1]
    exact hAvoid (key p) q hZero
  refine ⟨
    { machine := G.machine
      cell := G.room ∘ e
      array := D
      channels := _
      ports := out
      machine_size := ?_
      machine_avoid := G.originalAvoid
      cell_nested := fun p => G.roomNested (e p)
      cell_size := fun p => G.roomWidth (e p)
      cell_strips := fun p j C h => G.strips (e p) j C h
      cell_pair := fun p q h => G.roomPair (e.injective.ne h)
      array_count := hCount
      array_heights := hHeight
      array_slots := hSlots
      port_width := ?_
      port_pair := ?_
      active_clear := ?_
      no_outlet_clear := hAvoid'
      neighbor_clear := Y.ports_clear_guard out hStage hAvoid'
      normal_wall := ?_
      stage := Y.stage_readback D (ArrayBoundary.empty P movie scale) _ hStage
      transverse_guard := ?_
      normal_far := ?_ }, rfl, rfl, ?_, key, hKey⟩
  · intro j
    fin_cases j
    · change G.machine.upper 0 - G.machine.lower 0 = (((((M : ℕ) + 1) * width : ℕ)) : ℤ)
      rw [G.lateralSize 0 (by decide), add_sub_cancel_left, Nat.cast_mul]
    · change G.machine.upper 1 - G.machine.lower 1 = (((((M : ℕ) + 1) * width : ℕ)) : ℤ)
      rw [G.lateralSize 1 (by decide), add_sub_cancel_left, Nat.cast_mul]
    · exact G.depthSize
  · intro p j hj
    rw [(hKey p).2.2 j]
    exact hWidths (key p) j (hj.trans_eq (hKey p).2.1)
  · intro p q hn
    rw [(hKey p).1, (hKey q).1]
    exact hPair (key.injective.ne hn)
  · intro p q hq
    rw [(hKey p).1]
    exact hOwners (key p) q hq
  · intro p j hj
    rw [(hKey p).1]
    exact (hNormal (key p) j (hj.trans (hKey p).2.1)).1
  · intro p j hj
    rw [(hKey p).1]
    exact hTransverse (key p) j (fun h => hj (h.trans (hKey p).2.1.symm))
  · intro p j hj
    rw [(hKey p).1]
    have h := (hNormal (key p) j (hj.trans (hKey p).2.1)).2
    exact ⟨h.1, h.2.imp ((Int.ofNat_le.mpr hPadFar).trans ·) ((Int.ofNat_le.mpr hPadFar).trans ·)⟩
  · intro p c
    have hAxis : movie.succAbove c.normal = out.normal p := out.clipNormal_eq p
    change (far : ℤ) ≤ (out.footprint p).lower c.normal - base.lower c.normal ∨
      (far : ℤ) ≤ base.upper c.normal - (out.footprint p).upper c.normal
    rw [(hKey p).1]
    exact (hNormal (key p) c.normal (hAxis.trans (hKey p).2.1)).2.2

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead.machineOutput_of_positiveOutward_p2mProof_6274fdfabb6c := @ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead.machineOutput_of_positiveOutward_p2mProof_6274fdfabb6c
