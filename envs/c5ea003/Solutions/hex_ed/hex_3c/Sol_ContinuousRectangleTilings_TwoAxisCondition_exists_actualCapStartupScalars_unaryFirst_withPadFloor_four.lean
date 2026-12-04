-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_actualCapStartupScalars_unaryFirst_withPadFloor_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:31:31.412744+00:00
-- url     : https://prove2.me/submissions/14266560-59fa-4687-a948-ada6916d353f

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_c0.hex_6a.Def_RectangleTilingsPreselectedBatchParking
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_2d.hex_49.Def_RectangleTilingsCapLookaheadExtent
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_16.hex_4d.Def_RectangleTilingsUpperCapLookaheadAcrossGap
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_fb.hex_26.Def_RectangleTilingsWaitingLaneEnclosures
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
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
import Definitions.hex_cb.hex_3e.Def_RectangleTilingsScheduledCapWrapReadback
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_ea.hex_51.Def_RectangleTilingsProtectedFinalArrayCapStage
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_73.hex_e7.Def_RectangleTilingsSourceIndependentParking
import Definitions.hex_eb.hex_e7.Def_RectangleTilingsSharedRealizedUpperCap
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_ed.hex_bd.Def_RectangleTilingsEventRecodingWindows
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Theorems.hex_20.hex_83.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_mixedCapCollars_of_footprints_four
import Theorems.hex_b2.hex_00.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_appendCapLookahead_four
import Theorems.hex_c0.hex_c5.Thm_ContinuousRectangleTilings_exists_runCapCollarBox
import Theorems.hex_4c.hex_7d.Thm_ContinuousRectangleTilings_exists_periodic_capLookahead_of_actual_guard
import Theorems.hex_ed.hex_4a.Thm_ContinuousRectangleTilings_FixedRunParking_exists_unaryParkingConnectors
import Theorems.hex_2e.hex_86.Thm_ContinuousRectangleTilings_exists_uniformUnaryParkingChronology
import Theorems.hex_af.hex_75.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_positiveTimedNativeBatch_withClearance_four
import Theorems.hex_8d.hex_94.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_guarded_realizedUpperCap_avoidingProtectedRooms_far_four
import Theorems.hex_8f.hex_6f.Thm_ContinuousRectangleTilings_PreselectedTransverseLanes_exists_capWithFixedParkingBank_four
import Theorems.hex_4f.hex_d8.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_capReservations_forAttachedEvent_four

/-! Uniformly fill literal event-free slabs of an actual directional problem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule



theorem DirectionalHoleAdmissible.projected_width_bound {ambient B : HalfOpenLatticeBox 4}
    {movie : Fin 4} {M g₀ B₀ G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible ambient B movie M g₀ B₀ G kind)
    (hKind : kind.isBaseRun = false) (j : Fin 3) :
    (projectedLatticeBox B movie).upper j - (projectedLatticeBox B movie).lower j ≤ (B₀ : ℤ) := by
  cases kind with
  | bounded => exact h.side_condition (movie.succAbove j)
  | movieLong => exact h.side_condition (movie.succAbove j) (Fin.succAbove_ne _ _)
  | baseRun => cases hKind

theorem DirectionalHoleKind.base_gap_of_not_run {movie : Fin 4} (kind : DirectionalHoleKind movie)
    (hKind : kind.isBaseRun = false) (g₀ G : ℕ) (j : Fin 3) :
    kind.requiredGap g₀ G (movie.succAbove j) = G := by
  rw [DirectionalHoleKind.requiredGap.eq_def, if_neg (Fin.succAbove_ne _ _)]
  cases kind <;> first | rfl | cases hKind



end ContinuousRectangleTilings

end

/-! Actual projected geometry of cap-attached scheduled run wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

theorem ProjectedRodExterior.nonspanning_two_of_short_sides
    (ambient inner : HalfOpenLatticeBox 3) (normal : Fin 3) (bound : ℤ)
    (hNest : inner.IsNestedIn ambient)
    (hShort : ∀ j ≠ normal, inner.upper j - inner.lower j ≤ bound)
    (hAmbient : ∀ j, bound < ambient.upper j - ambient.lower j) :
    ProjectedRodExterior.NonspanningTwo ambient inner := by
  have hGap (j : Fin 3) (hj : j ≠ normal) :
      ambient.lower j < inner.lower j ∨ inner.upper j < ambient.upper j := by
    have hn := hNest j
    have hs := hShort j hj
    have ha := hAmbient j
    omega
  refine ⟨normal.succAbove (0 : Fin 2), normal.succAbove (1 : Fin 2), ?_,
    hGap _ (Fin.succAbove_ne _ _), hGap _ (Fin.succAbove_ne _ _)⟩
  intro he
  have hh : (0 : Fin 2) = 1 := Fin.succAbove_right_injective he
  cases hh

/-- The actual late outer run enclosure remains nonspanning when its
two short sides grow by the stated physical reach. Its normal length
is unrestricted, including when it absorbs a small gap to a wall. -/
theorem runCapEnclosure_nonspanning_two (ambient inner outer : HalfOpenLatticeBox 3)
    (normal : Fin 3) (bound reach : ℕ) (hNest : outer.IsNestedIn ambient)
    (hShort : ∀ j ≠ normal, inner.upper j - inner.lower j ≤ (bound : ℤ))
    (hGrow : ∀ j, inner.lower j - outer.lower j ≤ (reach : ℤ) ∧
      outer.upper j - inner.upper j ≤ (reach : ℤ))
    (hAmbient : ∀ j, ((bound + 2 * reach : ℕ) : ℤ) < ambient.upper j - ambient.lower j) :
    ProjectedRodExterior.NonspanningTwo ambient outer := by
  apply ProjectedRodExterior.nonspanning_two_of_short_sides ambient outer normal
    ((bound + 2 * reach : ℕ) : ℤ) hNest
  · intro j hj
    have hs := hShort j hj
    have hg := hGrow j
    push_cast
    omega
  · exact hAmbient

namespace ScheduledRunReserve

variable {A B W : HalfOpenLatticeBox 4} {movie normal : Fin 4}
variable {bottom top expansion : ℕ} {band : EventInterval}

theorem projected_nested (R : ScheduledRunReserve A B W movie normal bottom top expansion band) :
    (projectedLatticeBox W movie).IsNestedIn (projectedLatticeBox A movie) :=
  fun j => R.in_ambient (movie.succAbove j)



/-- A requested short-axis gap is inherited after subtracting the
actual wrapper expansion. The long normal axis is deliberately absent
from this statement: its original fixed g0 gap is not promoted to G. -/
theorem projected_short_axis_gaps
    (R : ScheduledRunReserve A B W movie normal bottom top expansion band)
    (hne : normal ≠ movie) {M g0 B0 G gap : ℕ}
    (hPhysical : DirectionalHoleAdmissible A B movie M g0 B0 G (.baseRun normal hne))
    (hGap : gap + expansion ≤ G) (j : Fin 3) (hj : movie.succAbove j ≠ normal) :
    ((projectedLatticeBox W movie).lower j = (projectedLatticeBox A movie).lower j ∨
      (gap : ℤ) ≤ (projectedLatticeBox W movie).lower j - (projectedLatticeBox A movie).lower j) ∧
    ((projectedLatticeBox W movie).upper j = (projectedLatticeBox A movie).upper j ∨
      (gap : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox W movie).upper j) := by
  have hRaw := hPhysical.boundary_gaps (movie.succAbove j)
  simp only [DirectionalHoleKind.requiredGap, if_neg (Fin.succAbove_ne _ _), if_neg hj] at hRaw
  have hExpansion := R.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
  have hNest := R.in_ambient (movie.succAbove j)
  have hContains := R.contains_hole (movie.succAbove j)
  have hGap' : (gap : ℤ) + (expansion : ℤ) ≤ (G : ℤ) := by exact_mod_cast hGap
  change (W.lower (movie.succAbove j) = A.lower (movie.succAbove j) ∨
      (gap : ℤ) ≤ W.lower (movie.succAbove j) - A.lower (movie.succAbove j)) ∧
    (W.upper (movie.succAbove j) = A.upper (movie.succAbove j) ∨
      (gap : ℤ) ≤ A.upper (movie.succAbove j) - W.upper (movie.succAbove j))
  constructor
  · rcases hRaw.1 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases hRaw.2 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end ScheduledRunReserve

end ContinuousRectangleTilings

end

/-! Extending the base of a run wrapper with positive cap space keeps
its original normal endpoints available for the eventual restoration. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings



/-- A nested port outside the extended reserve has the requested
separation from the actual inner wrapper in the same direction. -/
theorem HalfOpenLatticeBox.SeparatedBy.protected_runCapCollar {ambient inner outer Q : HalfOpenLatticeBox 3}
    {pad : ℤ} (hQ : Q.IsNestedIn ambient) (hPos : ∀ j, Q.lower j < Q.upper j)
    (hPad : ∀ j, (outer.lower j = ambient.lower j ∨ pad ≤ inner.lower j - outer.lower j) ∧
      (outer.upper j = ambient.upper j ∨ pad ≤ outer.upper j - inner.upper j))
    (hApart : Q.SeparatedBy outer 0) : Q.SeparatedBy inner pad := by
  obtain ⟨j, hj⟩ := hApart
  refine ⟨j, ?_⟩
  have hPos' := hPos j
  have hN := hQ j
  obtain ⟨hl, hu⟩ := hPad j
  rcases hj with h | h
  · left
    rcases hl with hl | hl <;> omega
  · right
    rcases hu with hu | hu <;> omega


theorem runCapCollar_width {ambient inner outer : HalfOpenLatticeBox 3} (pad : ℤ)
    (hRoom : ∀ j, pad ≤ ambient.upper j - ambient.lower j)
    (hNested : inner.IsNestedIn outer)
    (hPad : ∀ j, (outer.lower j = ambient.lower j ∨ pad ≤ inner.lower j - outer.lower j) ∧
      (outer.upper j = ambient.upper j ∨ pad ≤ outer.upper j - inner.upper j)) :
    ∀ j, pad ≤ outer.upper j - outer.lower j := by
  intro j
  have h := hNested j
  have hA := hRoom j
  obtain ⟨hl, hu⟩ := hPad j
  rcases hl with hl | hl <;> rcases hu with hu | hu <;> omega

end ContinuousRectangleTilings

end

/-! Native lookahead enclosures for regular guards and whole run reserves. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000

namespace ContinuousRectangleTilings



theorem CapLookaheadExtent.enlargeReach {M : ℕ+} {A F guard E : HalfOpenLatticeBox 3}
    {width margin lo hi : ℕ} (h : CapLookaheadExtent M A F guard E width margin lo) (hh : lo ≤ hi) :
    CapLookaheadExtent M A F guard E width margin hi :=
  { h with growth := fun j =>
      ⟨(h.growth j).1.trans (Int.ofNat_le.mpr hh), (h.growth j).2.trans (Int.ofNat_le.mpr hh)⟩ }

theorem exists_regular_capLookaheadExtent
    (M : ℕ+) (A F guard : HalfOpenLatticeBox 3) (width margin reach bound : ℕ)
    (hF : F.IsNestedIn A) (hGuard : guard.IsNestedIn A)
    (hGrow : ∀ j, F.lower j - guard.lower j ≤ (reach : ℤ) ∧ guard.upper j - F.upper j ≤ (reach : ℤ))
    (hWidth : ∀ j, F.upper j - F.lower j ≤ (bound : ℤ))
    (hRoom : ∀ j, ((bound + 2 * (reach + width) + (M : ℕ) : ℕ) : ℤ) < A.upper j - A.lower j)
    (hWall : ∀ j,
      (F.lower j = A.lower j ∨ ((reach + width + (M : ℕ) + margin : ℕ) : ℤ) ≤ F.lower j - A.lower j) ∧
      (F.upper j = A.upper j ∨ ((reach + width + (M : ℕ) + margin : ℕ) : ℤ) ≤ A.upper j - F.upper j)) :
    ∃ E, CapLookaheadExtent M A F guard E width margin (bound + 2 * (reach + width) + (M : ℕ)) := by
  have room (j : Fin 3) : (bound : ℤ) < A.upper j - A.lower j := by
    have hh := hRoom j
    push_cast at hh
    omega
  obtain ⟨E, hgE, hEA, hPeriod, hWide, hWall, hg, hProtect⟩ :=
    exists_periodic_capLookahead_of_actual_guard A F guard M reach width margin bound hF hGuard hGrow
      hWidth room hWall
  have hNonspan := ProjectedRodExterior.nonspanning_two_of_short_sides A E 0 _ hEA
    (fun j _ => (hWide j).2) hRoom
  refine ⟨E, ⟨hgE, hEA, ?_, ⟨0, 1, by decide, hPeriod _, hPeriod _⟩, hNonspan, hWall, hg, hProtect⟩⟩
  intro j
  have hh := (hWide j).1
  push_cast at hh
  omega

theorem exists_run_capLookaheadExtent
    {A B V : HalfOpenLatticeBox 4} {movie axis : Fin 4}
    {bottom top expansion : ℕ} {band : EventInterval}
    (S : ScheduledRunReserve A B V movie axis bottom top expansion band)
    (hAxis : axis ≠ movie) (M : ℕ+) (width margin g0 B0 G : ℕ)
    (hPeriod : (M : ℕ) ∣ width)
    (hVPeriod : ∀ j ≠ movie, (M : ℤ) ∣ V.upper j - V.lower j)
    (hB : DirectionalHoleAdmissible A B movie M g0 B0 G (.baseRun axis hAxis))
    (hG : width + margin + expansion ≤ G)
    (hRoom : ∀ j ≠ movie, ((expansion + 2 * (width + margin) : ℕ) : ℤ) < A.upper j - A.lower j) :
    ∃ E, CapLookaheadExtent M (projectedLatticeBox A movie) (projectedLatticeBox B movie)
      (projectedLatticeBox V movie) E width margin (expansion + width + margin) := by
  obtain ⟨normal, hNormal⟩ := Fin.exists_succAbove_eq hAxis
  let base := projectedLatticeBox A movie
  let R := projectedLatticeBox V movie
  let F := projectedLatticeBox B movie
  have hShort {j : Fin 3} (hj : j ≠ normal) : movie.succAbove j ≠ axis :=
    fun he => hj (Fin.succAbove_right_injective (he.trans hNormal.symm))
  have hFace (j : Fin 3) :
      let need : ℤ := ((if j = normal then 0 else width + margin : ℕ) : ℤ)
      (R.lower j = base.lower j ∨ need ≤ R.lower j - base.lower j) ∧
        (R.upper j = base.upper j ∨ need ≤ base.upper j - R.upper j) := by
    by_cases he : j = normal
    · have h := S.projected_nested j
      change base.lower j ≤ R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j ≤ base.upper j at h
      simpa [he] using And.intro (Or.inr (show 0 ≤ R.lower j - base.lower j by omega) :
        R.lower j = base.lower j ∨ 0 ≤ R.lower j - base.lower j)
        (Or.inr (show 0 ≤ base.upper j - R.upper j by omega) :
          R.upper j = base.upper j ∨ 0 ≤ base.upper j - R.upper j)
    · simpa only [he, if_false] using S.projected_short_axis_gaps hAxis hB hG j (hShort he)
  obtain ⟨E, hRE, hEA, hEPeriod, _, hPad, hGrowth, hWall⟩ := exists_runCapCollarBox base R normal M 0
    width margin (Nat.zero_le _) hPeriod S.projected_nested
    (fun j => hVPeriod (movie.succAbove j) (Fin.succAbove_ne _ _)) (fun j => (hFace j).1)
    (fun j => (hFace j).2)
  have hWide (j : Fin 3) : (width : ℤ) ≤ base.upper j - base.lower j := by
    have hh := hRoom (movie.succAbove j) (Fin.succAbove_ne _ _)
    change _ < base.upper j - base.lower j at hh
    push_cast at hh
    omega
  have hNonspan : ProjectedRodExterior.NonspanningTwo base E :=
    runCapEnclosure_nonspanning_two base R E normal expansion (width + margin) hEA
      (fun j hj => S.transverse_width _ (Fin.succAbove_ne _ _) (hShort hj)) hGrowth
      (fun j => hRoom (movie.succAbove j) (Fin.succAbove_ne _ _))
  have hGrowth' (j : Fin 3) : F.lower j - E.lower j ≤ ((expansion + width + margin : ℕ) : ℤ) ∧
      E.upper j - F.upper j ≤ ((expansion + width + margin : ℕ) : ℤ) := by
    have h := hGrowth j
    have hh := S.transverse_expansion (movie.succAbove j) (Fin.succAbove_ne _ _)
    change F.lower j - R.lower j ≤ (expansion : ℤ) ∧ R.upper j - F.upper j ≤ (expansion : ℤ) at hh
    push_cast at h ⊢
    exact ⟨by omega, by omega⟩
  have hIndices : normal.succAbove (0 : Fin 2) ≠ normal.succAbove (1 : Fin 2) := by
    intro he
    have hh : (0 : Fin 2) = 1 := Fin.succAbove_right_injective he
    cases hh
  refine ⟨E, ⟨hRE, hEA, runCapCollar_width width hWide hRE hPad,
    ⟨_, _, hIndices, hEPeriod _ (Fin.succAbove_ne _ _), hEPeriod _ (Fin.succAbove_ne _ _)⟩,
    hNonspan, hWall, hGrowth', ?_⟩⟩
  intro Q hQ hPos hSep
  exact hSep.protected_runCapCollar hQ hPos hPad

end ContinuousRectangleTilings

/-! Every raw physical footprint meeting a scheduled short band is
separated in actual base space, including its admissible one-axis runs. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings











theorem physicalMovieBandInventory_projected_separation {ι : Type*}
    (I : Finset ι) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval)
    (G : ℤ) (hWidth : band.upper - band.lower ≤ G)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) G) :
    (physicalMovieBandInventory I B movie band : Set ι).Pairwise
      fun p q => (projectedLatticeBox (B p) movie).SeparatedBy (projectedLatticeBox (B q) movie) G := by
  intro p hp q hq hpq
  obtain ⟨hIp, z, hz, hzp⟩ := (mem_physicalMovieBandInventory I B movie band p).mp hp
  obtain ⟨hIq, t, ht, htq⟩ := (mem_physicalMovieBandInventory I B movie band q).mp hq
  exact (hSep hIp hIq hpq).projected_of_shortMovieBand movie band.lower band.upper z t hWidth
    ⟨hz.1, hz.2, hzp.1, hzp.2⟩ ⟨ht.1, ht.2, htq.1, htq.2⟩



end ContinuousRectangleTilings

end

/-! Base geometry shared by complete runs in either orientation. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings





namespace ScheduledRunFootprint

variable {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
  {M bottom top expansion : ℕ} {band : EventInterval}
  (R : ScheduledRunFootprint A B movie normal M bottom top expansion band)



theorem cap_active_iff {g0 B0 G : ℕ} {kind : DirectionalHoleKind movie}
    (hB : DirectionalHoleAdmissible A B movie M g0 B0 G kind)
    (hBand : A.lower movie + (bottom : ℤ) ≤ band.lower ∧ band.upper ≤ A.upper movie - (top : ℤ))
    (upper : Bool) (height : ℕ) (hHeight : height < g0)
    (hCap : if upper then height ≤ top else height ≤ bottom) (z : ℤ)
    (hz : if upper then A.upper movie - (height : ℤ) ≤ z ∧ z < A.upper movie
      else A.lower movie ≤ z ∧ z < A.lower movie + (height : ℤ)) :
    (R.reserve.lower movie ≤ z ∧ z < R.reserve.upper movie) ↔
      (if upper then B.upper movie = A.upper movie else B.lower movie = A.lower movie) := by
  have hPhysical := hB.cap_active_iff upper height hHeight z hz
  refine ⟨?_, fun h => ?_⟩
  · intro h
    cases upper
    · by_contra hn
      change B.lower movie ≠ A.lower movie at hn
      have he := R.geometry.movie_window.1
      rw [directionalRunWindowLower, if_neg hn] at he
      simp only [Bool.false_eq_true, if_false] at hCap hz
      have hCap' : (height : ℤ) ≤ bottom := Int.ofNat_le.mpr hCap
      omega
    · by_contra hn
      change B.upper movie ≠ A.upper movie at hn
      have he := R.geometry.movie_window.2
      rw [directionalRunWindowUpper, if_neg hn] at he
      simp only [if_true] at hCap hz
      have hCap' : (height : ℤ) ≤ top := Int.ofNat_le.mpr hCap
      omega
  · obtain ⟨hl, hh⟩ := hPhysical.mpr h
    have hN := R.geometry.contains_hole movie
    exact ⟨hN.1.trans hl, hh.trans_le hN.2.2⟩

end ScheduledRunFootprint

end ContinuousRectangleTilings

/-! The cap and its adjacent event band share the same transverse
separation of the original physical boxes. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings



theorem mem_attachedMovieBand_of_band {ι : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top : ℕ) (band : EventInterval)
    {p : ι} (hp : p ∈ physicalMovieBandInventory I B movie band) :
    p ∈ physicalMovieBandInventory I B movie (attachedMovieBand A movie bottom top band) := by
  obtain ⟨hI, z, hBand, hP⟩ := (mem_physicalMovieBandInventory I B movie band p).mp hp
  apply (mem_physicalMovieBandInventory I B movie _ p).mpr
  refine ⟨hI, z, ⟨?_, ?_⟩, hP⟩
  · change runBandLower A movie bottom band ≤ z
    unfold runBandLower
    have hB := Int.natCast_nonneg bottom
    split <;> omega
  · change z < runBandUpper A movie top band
    unfold runBandUpper
    have hT := Int.natCast_nonneg top
    split <;> omega

theorem mem_attachedMovieBand_of_cap {ι : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top : ℕ) (band : EventInterval)
    (upper : Bool) (hBottom : 0 < bottom) (hTop : 0 < top)
    (hAt : if upper then band.upper = A.upper movie - (top : ℤ)
      else band.lower = A.lower movie + (bottom : ℤ))
    {p : ι} (hp : p ∈ physicalCapInventory I A B movie upper)
    (hPos : (B p).lower movie < (B p).upper movie) :
    p ∈ physicalMovieBandInventory I B movie (attachedMovieBand A movie bottom top band) := by
  obtain ⟨hI, hTouch⟩ := (mem_physicalCapInventory I A B movie upper p).mp hp
  have hb : (0 : ℤ) < bottom := by exact_mod_cast hBottom
  have ht : (0 : ℤ) < top := by exact_mod_cast hTop
  have hOrder := band.ordered
  apply (mem_physicalMovieBandInventory I B movie _ p).mpr
  refine ⟨hI, ?_⟩
  cases upper
  · change band.lower = A.lower movie + (bottom : ℤ) at hAt
    change (B p).lower movie = A.lower movie at hTouch
    refine ⟨A.lower movie, ⟨?_, ?_⟩, by omega, by omega⟩
    · change runBandLower A movie bottom band ≤ A.lower movie
      simp [runBandLower, hAt]
    · change A.lower movie < runBandUpper A movie top band
      unfold runBandUpper
      split <;> omega
  · change band.upper = A.upper movie - (top : ℤ) at hAt
    change (B p).upper movie = A.upper movie at hTouch
    refine ⟨A.upper movie - 1, ⟨?_, ?_⟩, by omega, by omega⟩
    · change runBandLower A movie bottom band ≤ A.upper movie - 1
      unfold runBandLower
      split <;> omega
    · change A.upper movie - 1 < runBandUpper A movie top band
      simp [runBandUpper, hAt]





/-- Enclosures of absent and active owners remain separated even if the
physical boxes occupy disjoint movie times. -/
theorem physicalCapLookahead_separation {ι κ : Type}
    (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (bottom top : ℕ) (band : EventInterval) (upper : Bool)
    (hBottom : 0 < bottom) (hTop : 0 < top)
    (hAt : if upper then band.upper = A.upper movie - (top : ℤ)
      else band.lower = A.lower movie + (bottom : ℤ))
    (hPos : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (G activeReach lookaheadReach clearance : ℤ)
    (hBand : ((band.width + bottom + top : ℕ) : ℤ) ≤ G)
    (hGap : clearance + (max activeReach lookaheadReach) + lookaheadReach ≤ G)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) G)
    (K : Finset κ) (owner : κ → ι) (X : κ → HalfOpenLatticeBox 3)
    (E : ι → HalfOpenLatticeBox 3)
    (hActive : ∀ p ∈ K, owner p ∈ physicalCapInventory I A B movie upper)
    (hX : ∀ p ∈ K, ∀ j,
      (projectedLatticeBox (B (owner p)) movie).lower j - (X p).lower j ≤ activeReach ∧
      (X p).upper j - (projectedLatticeBox (B (owner p)) movie).upper j ≤ activeReach)
    (hE : ∀ p ∈ capLookaheadInventory I A B movie band upper, ∀ j,
      (projectedLatticeBox (B p) movie).lower j - (E p).lower j ≤ lookaheadReach ∧
      (E p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ lookaheadReach) :
    ((capLookaheadInventory I A B movie band upper : Set ι).Pairwise fun p q =>
      (E p).SeparatedBy (E q) clearance) ∧
    ∀ p ∈ K, ∀ q ∈ capLookaheadInventory I A B movie band upper,
      (X p).SeparatedBy (E q) clearance := by
  classical
  let J := capLookaheadInventory I A B movie band upper
  have hWidth : (attachedMovieBand A movie bottom top band).upper -
      (attachedMovieBand A movie bottom top band).lower ≤ G :=
    (runBand_width A movie bottom top band).trans hBand
  have hMember (p : ι) (hp : p ∈ J) :
      p ∈ physicalMovieBandInventory I B movie (attachedMovieBand A movie bottom top band) ∧
      p ∉ physicalCapInventory I A B movie upper := by
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hp
    exact ⟨mem_attachedMovieBand_of_band I A B movie bottom top band hp, hn⟩
  have hProjected := physicalMovieBandInventory_projected_separation I B movie
    (attachedMovieBand A movie bottom top band) G hWidth hSep
  have hActiveGap : clearance + activeReach + lookaheadReach ≤ G := by
    have hh := le_max_left activeReach lookaheadReach
    omega
  have hLookaheadGap : clearance + lookaheadReach + lookaheadReach ≤ G := by
    have hh := le_max_right activeReach lookaheadReach
    omega
  refine ⟨?_, ?_⟩
  · intro p hp q hq hn
    have h := hProjected (hMember p hp).1 (hMember q hq).1 hn
    exact (h.lower_gap hLookaheadGap).expanded_both (hE p hp) (hE q hq)
  · intro p hp q hq
    have ha := hActive p hp
    have hi := (mem_physicalCapInventory I A B movie upper (owner p)).mp ha
    have hm := mem_attachedMovieBand_of_cap I A B movie bottom top band upper hBottom hTop hAt
      ha (hPos (owner p) hi.1)
    have hn : owner p ≠ q := fun he => (hMember q hq).2 (he ▸ ha)
    have h := hProjected hm (hMember q hq).1 hn
    exact (h.lower_gap hActiveGap).expanded_both (hX p hp) (hE q hq)

end ContinuousRectangleTilings

/-! Appending native lookahead around every physical box absent in a
cap but present in the adjacent scheduled band. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000

noncomputable section

namespace ContinuousRectangleTilings

theorem exists_scheduled_capLookaheadExtents_of_footprints
    {ι β : Type}
    (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
    (eventBand : β → EventInterval) (band : EventInterval) (upper : Bool)
    (M : ℕ+) (g0 B0 G bottom top expansion width margin reach : ℕ)
    (pack : ∀ p : PhysicalRunIndex I kind,
      ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top expansion (eventBand (assign p)))
    (hAdmissible : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (regularGuard : ι → HalfOpenLatticeBox 3)
    (hRegular : ∀ p ∈ capLookaheadInventory I A B movie band upper, (kind p).isBaseRun = false →
      (regularGuard p).IsNestedIn (projectedLatticeBox A movie) ∧
        ∀ j, (projectedLatticeBox (B p) movie).lower j - (regularGuard p).lower j ≤ (reach : ℤ) ∧
          (regularGuard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (reach : ℤ))
    (hWidth : (M : ℕ) ∣ width)
    (hRegularG : reach + width + (M : ℕ) + margin ≤ G)
    (hRunG : width + margin + expansion ≤ G)
    (hRegularRoom : ∀ j ≠ movie, ((B0 + 2 * (reach + width) + (M : ℕ) : ℕ) : ℤ) <
      A.upper j - A.lower j)
    (hRunRoom : ∀ j ≠ movie, ((expansion + 2 * (width + margin) : ℕ) : ℤ) < A.upper j - A.lower j) :
    let J := capLookaheadInventory I A B movie band upper
    let size := max (B0 + 2 * (reach + width) + (M : ℕ)) (expansion + width + margin)
    ∃ (guard E : ι → HalfOpenLatticeBox 3),
      (∀ p ∈ J, (kind p).isBaseRun = false → guard p = regularGuard p) ∧
      (∀ p ∈ J, ∀ (hp : p ∈ I) (hr : (kind p).isBaseRun = true),
        guard p = projectedLatticeBox (pack ⟨p, hp, hr⟩).reserve movie) ∧
      ∀ p ∈ J, CapLookaheadExtent M (projectedLatticeBox A movie) (projectedLatticeBox (B p) movie)
        (guard p) (E p) width margin size := by
  classical
  intro J size
  let guard (p : ι) := if h : p ∈ I ∧ (kind p).isBaseRun = true then
    projectedLatticeBox (pack ⟨p, h⟩).reserve movie else regularGuard p
  have hRun (p : ι) (hp : p ∈ I) (hr : (kind p).isBaseRun = true) :
      guard p = projectedLatticeBox (pack ⟨p, hp, hr⟩).reserve movie := dif_pos ⟨hp, hr⟩
  have hReg (p : ι) (h : (kind p).isBaseRun = false) : guard p = regularGuard p := by
    simp [guard, h]
  have each (p : ↥J) : ∃ E, CapLookaheadExtent M (projectedLatticeBox A movie)
      (projectedLatticeBox (B p.val) movie) (guard p.val) E width margin size := by
    obtain ⟨hp, _⟩ := Finset.mem_sdiff.mp p.property
    have hI := ((mem_physicalMovieBandInventory I B movie band p.val).mp hp).1
    have h := hAdmissible p.val hI
    cases hr : (kind p.val).isBaseRun
    · obtain ⟨hg, hGrow⟩ := hRegular p.val p.property hr
      have hWall (j : Fin 3) := h.boundary_gaps (movie.succAbove j)
      have hGap {j : Fin 3} := (kind p.val).base_gap_of_not_run hr g0 G j
      have hB (j : Fin 3) :
          ((projectedLatticeBox (B p.val) movie).lower j = (projectedLatticeBox A movie).lower j ∨
              ((reach + width + (M : ℕ) + margin : ℕ) : ℤ) ≤
                (projectedLatticeBox (B p.val) movie).lower j - (projectedLatticeBox A movie).lower j) ∧
            ((projectedLatticeBox (B p.val) movie).upper j = (projectedLatticeBox A movie).upper j ∨
              ((reach + width + (M : ℕ) + margin : ℕ) : ℤ) ≤
                (projectedLatticeBox A movie).upper j - (projectedLatticeBox (B p.val) movie).upper j) := by
        have hh := hWall j
        rw [hGap] at hh
        exact ⟨hh.1.imp_right ((Int.ofNat_le.mpr hRegularG).trans),
          hh.2.imp_right ((Int.ofNat_le.mpr hRegularG).trans)⟩
      obtain ⟨E, hE⟩ := exists_regular_capLookaheadExtent M (projectedLatticeBox A movie)
        (projectedLatticeBox (B p.val) movie) (regularGuard p.val) width margin reach B0
        (fun j => h.nested (movie.succAbove j)) hg hGrow (h.projected_width_bound hr)
        (fun j => hRegularRoom (movie.succAbove j) (Fin.succAbove_ne _ _)) hB
      rw [hReg p.val hr]
      exact ⟨E, hE.enlargeReach (le_max_left _ _)⟩
    · let run : PhysicalRunIndex I kind := ⟨p.val, hI, hr⟩
      have hk := physicalRunAxis_kind run
      change kind p.val = _ at hk
      rw [hk] at h
      obtain ⟨E, hE⟩ := exists_run_capLookaheadExtent (pack run).geometry
        (physicalRunAxis run).property M width margin g0 B0 G hWidth (pack run).periodic_base h hRunG hRunRoom
      rw [hRun p.val hI hr]
      exact ⟨E, hE.enlargeReach (le_max_right _ _)⟩
  choose room data using each
  let E (p : ι) := if hp : p ∈ J then room ⟨p, hp⟩ else guard p
  refine ⟨guard, E, fun p _ => hReg p, fun p _ => hRun p, ?_⟩
  intro p hp
  rw [show E p = room ⟨p, hp⟩ from dif_pos hp]
  exact data ⟨p, hp⟩



/-- Add the actual temporary enclosures without modifying the original
projected physical omission. Every appended collar has zero outlets. -/
theorem TwoAxisCondition.exists_appendScheduledCapLookahead_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ {ι κ : Type}
    (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (bottom top : ℕ) (band : EventInterval) (upper : Bool)
    (hBottom : 0 < bottom) (hTop : 0 < top)
    (hAt : if upper then band.upper = A.upper movie - (top : ℤ)
      else band.lower = A.lower movie + (bottom : ℤ))
    (hPos : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (start : ℤ) (height pad coarse width reach : ℕ) (radius space : ℤ)
    (G activeReach : ℤ)
    (hHeight : cutoff ≤ height) (hSpace : 0 ≤ space)
    (hWidth : max cutoff (max pad coarse) ≤ width) (hSpaceWidth : 2 * space ≤ (width : ℤ))
    (hBand : ((band.width + bottom + top : ℕ) : ℤ) ≤ G)
    (hGap : (6 * (coarse : ℤ) + 1) + (max activeReach (reach : ℤ)) + (reach : ℤ) ≤ G)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) G)
    (K : Finset κ) (owner : κ → ι) (F : κ → HalfOpenLatticeBox 3)
    (X : MixedCapCollars P M movie (projectedLatticeBox A movie) K F start height pad coarse radius space)
    (hActive : ∀ p ∈ K, owner p ∈ physicalCapInventory I A B movie upper)
    (hX : ∀ p ∈ K, ∀ j,
      (projectedLatticeBox (B (owner p)) movie).lower j - (X.outer p).lower j ≤ activeReach ∧
      (X.outer p).upper j - (projectedLatticeBox (B (owner p)) movie).upper j ≤ activeReach)
    (guard E : ι → HalfOpenLatticeBox 3),
    let J := capLookaheadInventory I A B movie band upper
    let base := projectedLatticeBox A movie
    (∀ p ∈ J, CapLookaheadExtent M base (projectedLatticeBox (B p) movie)
      (guard p) (E p) width (4 * coarse) reach) →
    ∃ F₀ : ι → HalfOpenLatticeBox 3,
    ∃ Y : MixedCapCollars P M movie base (K.disjSum J) (Sum.elim F F₀) start height pad coarse radius space,
      (K.disjSum J).biUnion (fun p => ((Sum.elim F F₀) p).finsetCells) = K.biUnion (fun p => (F p).finsetCells) ∧
      (∀ p, Y.outer (.inl p) = X.outer p) ∧
      (∀ p, Y.outer (.inr p) = E p) ∧
      (∀ p (hp : p ∈ J), (Y.collars ⟨.inr p, Finset.inr_mem_disjSum.mpr hp⟩).count = 0) ∧
      ∀ q : ↥K, (Y.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = (X.collars q).count := by
  obtain ⟨cutoff, build⟩ := hP.exists_appendCapLookahead_four M hM
  refine ⟨cutoff, ?_⟩
  intro ι κ I A B movie bottom top band upper hBottom hTop hAt hPos start height pad coarse width reach
    radius space G activeReach hHeight hSpace hWidth hSpaceWidth hBand hGap hSep K owner F X hActive hX
    guard E J base hExtent
  obtain ⟨hEsep, hXsep⟩ := physicalCapLookahead_separation I A B movie bottom top band upper hBottom hTop
    hAt hPos G activeReach reach (6 * (coarse : ℤ) + 1) hBand hGap hSep K owner X.outer E hActive hX
    (fun p hp => (hExtent p hp).growth)
  have hWidth' (p : ι) (hp : p ∈ J) (j : Fin 3) :
      (cutoff : ℤ) ≤ (E p).upper j - (E p).lower j ∧
        2 * space ≤ (E p).upper j - (E p).lower j ∧
        ((max pad coarse : ℕ) : ℤ) ≤ (E p).upper j - (E p).lower j :=
    ⟨(Int.ofNat_le.mpr ((le_max_left _ _).trans hWidth)).trans ((hExtent p hp).wide j),
      hSpaceWidth.trans ((hExtent p hp).wide j),
      (Int.ofNat_le.mpr ((le_max_right _ _).trans hWidth)).trans ((hExtent p hp).wide j)⟩
  have hWall (p : ι) (hp : p ∈ J) (j : Fin 3) :
      ((E p).lower j = base.lower j ∨ 4 * (coarse : ℤ) ≤ (E p).lower j - base.lower j) ∧
        ((E p).upper j = base.upper j ∨ 4 * (coarse : ℤ) ≤ base.upper j - (E p).upper j) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hExtent p hp).wall j
  obtain ⟨F₀, Y, hRead, hOld, hNew, hCount, hActiveCount, _⟩ := build X J E hHeight hSpace (fun p hp => (hExtent p hp).nested) hWidth'
    (fun p hp => (hExtent p hp).period) (fun p hp => (hExtent p hp).nonspanning)
    (fun p hp j => (hWall p hp j).1) (fun p hp j => (hWall p hp j).2) hEsep hXsep
  exact ⟨F₀, Y, hRead, hOld, hNew, hCount, hActiveCount⟩

end ContinuousRectangleTilings

end

/-! Read the exact wrapped physical omission on each outer cap. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

namespace ContinuousRectangleTilings



/-- The positive cap's projected input denotes exactly the local slice
of the globally wrapped physical union. -/
theorem scheduledMovieFootprintBox_cap_readback
    {ι β : Type}
    (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
    (band : β → EventInterval) (M g0 B0 G bottom top expansion : ℕ)
    (pack : ∀ p : PhysicalRunIndex I kind,
      ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top expansion (band (assign p)))
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hBands : ∀ p : PhysicalRunIndex I kind,
      A.lower movie + (bottom : ℤ) ≤ (band (assign p)).lower ∧
        (band (assign p)).upper ≤ A.upper movie - (top : ℤ))
    (upper : Bool) (height : ℕ) (hHeight : height < g0)
    (hCap : if upper then height ≤ top else height ≤ bottom) :
    let start := if upper then A.upper movie - (height : ℤ) else A.lower movie
    let J := physicalCapInventory I A B movie upper
    let W := scheduledMovieFootprintBox pack
    let base := projectedLatticeBox A movie
    (I.biUnion (fun p => (W p).finsetCells)) ∩ extrudedRegion movie start height base.finsetCells =
      extrudedRegion movie start height (J.biUnion (fun p => (projectedLatticeBox (W p) movie).finsetCells)) := by
  classical
  intro start J W base
  have hNest (p : ι) (hp : p ∈ I) : (projectedLatticeBox (W p) movie).IsNestedIn base := by
    cases hr : (kind p).isBaseRun
    · intro j
      simp only [W, scheduledMovieFootprintBox, hr, Bool.false_eq_true, and_false, dite_false]
      exact (hGeom p hp).nested (movie.succAbove j)
    · have hh : W p = (pack ⟨p, hp, hr⟩).reserve := dif_pos ⟨hp, hr⟩
      rw [hh]
      exact (pack ⟨p, hp, hr⟩).geometry.projected_nested
  have hTime (p : ι) (hp : p ∈ I) (z : ℤ)
      (hz : start ≤ z ∧ z < start + (height : ℤ)) :
      ((W p).lower movie ≤ z ∧ z < (W p).upper movie) ↔ p ∈ J := by
    have hz' : if upper then A.upper movie - (height : ℤ) ≤ z ∧ z < A.upper movie
        else A.lower movie ≤ z ∧ z < A.lower movie + (height : ℤ) := by
      cases upper
      · simpa only [start, Bool.false_eq_true, if_false] using hz
      · simpa only [start, if_true, sub_add_cancel] using hz
    rw [mem_physicalCapInventory, and_iff_right hp]
    cases hr : (kind p).isBaseRun
    · have hh : W p = B p := by simp [W, scheduledMovieFootprintBox, hr]
      rw [hh]
      exact (hGeom p hp).cap_active_iff upper height hHeight z hz'
    · have hh : W p = (pack ⟨p, hp, hr⟩).reserve := dif_pos ⟨hp, hr⟩
      rw [hh]
      exact (pack ⟨p, hp, hr⟩).cap_active_iff (hGeom p hp) (hBands _) upper height hHeight hCap z hz'
  have hBox (p : ι) (u : Site 4) :
      u ∈ (W p).finsetCells ↔
        ((W p).lower movie ≤ u movie ∧ u movie < (W p).upper movie) ∧
          movie.removeNth u ∈ (projectedLatticeBox (W p) movie).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
    · rintro ⟨h, hProj⟩ j
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · exact h
      · exact hProj k
  ext u
  simp only [Finset.mem_inter, Finset.mem_biUnion, mem_extrudedRegion, hBox]
  constructor
  · rintro ⟨⟨p, hp, hMovie, hBase⟩, hl, hu, _⟩
    exact ⟨hl, hu, p, (hTime p hp (u movie) ⟨hl, hu⟩).mp hMovie, hBase⟩
  · rintro ⟨hl, hu, p, hp, hBase⟩
    have hpI := ((mem_physicalCapInventory I A B movie upper p).mp hp).1
    exact ⟨⟨p, hpI, (hTime p hpI (u movie) ⟨hl, hu⟩).mpr hp, hBase⟩,
      hl, hu, (hNest p hpI).finsetCells_subset hBase⟩





end ContinuousRectangleTilings

end

/-! Extending the final event's cap lookahead across a short stationary
gap does not add any absent physical owner. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)





theorem upperCapReachBand_width (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hNear : A.upper movie - (top : ℤ) - (S.recodingHeight : ℤ) < (S.band C).upper) :
    (S.upperCapReachBand C hC).width ≤ maxWidth + S.recodingHeight := by
  have hb := (S.band C).width_cast
  have hMax : ((S.band C).width : ℤ) ≤ maxWidth := Int.ofNat_le.mpr (S.band_bounds C hC).2.2.2
  apply Int.ofNat_le.mp
  rw [(S.upperCapReachBand C hC).width_cast]
  change A.upper movie - (top : ℤ) - (S.band C).lower ≤ (((maxWidth + S.recodingHeight : ℕ) : ℤ))
  push_cast
  omega



end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! The actual upper cap uses either a standalone inward collar or
the collector-facing collar of the unique last event core. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)



end ScheduledDirectionalMovie

namespace UpperCapRecodingWindow



variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}



theorem crossing_eq_reachBand (R : UpperCapRecodingWindow S)
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hDir : S.towardCollector C = false) (hWindow : R.window = S.recodingInterval C) :
    R.crossing = S.upperCapReachBand C hC := by
  apply EventInterval.ext
  · change R.window.upper = (S.band C).lower
    rw [hWindow]
    simp only [ScheduledDirectionalMovie.recodingInterval, hDir, EventInterval.recodingWindow,
      Bool.false_eq_true, if_false]
  · rfl

theorem crossing_width_le (R : UpperCapRecodingWindow S) : R.crossing.width ≤ maxWidth + S.recodingHeight := by
  rcases R.location with ⟨hFinish, _⟩ | ⟨C, hC, hNear, hDir, hWindow, _⟩
  · have hZero : R.crossing.width = 0 := by
      apply Int.ofNat_inj.mp
      rw [R.crossing.width_cast]
      change A.upper movie - (top : ℤ) - R.window.upper = (0 : ℤ)
      rw [hFinish, sub_self]
    rw [hZero]
    exact Nat.zero_le _
  · rw [R.crossing_eq_reachBand C hC hDir hWindow]
    exact S.upperCapReachBand_width C hC hNear



end UpperCapRecodingWindow
end ContinuousRectangleTilings

end

/-! The periodic lower cap fills around the actual oriented run
wrappers, using exactly the same reserves as the rest of the movie. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ScheduledMovieRealization.wrappedPhysical_eq_footprintBox
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S) :
    W.wrappedPhysical = I.biUnion (fun p => (scheduledMovieFootprintBox W.runFootprint p).finsetCells) := by
  unfold ScheduledMovieRealization.wrappedPhysical
  apply Finset.biUnion_congr rfl
  intro p _
  unfold ScheduledMovieRealization.physicalBox scheduledMovieFootprintBox
  split_ifs <;> rfl



end ContinuousRectangleTilings

end

/-! A cap and its adjacent event may use one parking window while keeping
different original emission faces and the same preselected bank. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
noncomputable section

namespace ContinuousRectangleTilings.PreselectedTransverseLanes

open ProjectedArray
open scoped Classical

theorem exists_uniform_timedBatchParking_earlyTransverse_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧ ∀ minWidth slotNeed : ℕ,
    ∃ slot : ℕ, 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ {ι κ ν : Type} [Fintype ν] {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
      {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
      (key : ν ↪ ι) (source : ν → PeriodicMovieClip M movie) (hKey : ∀ p, key p ∈ I)
      (W : EventInterval) (arrival : ℤ) (slack upper : ℕ),
    0 < Fintype.card ν → Fintype.card ν * slot ≤ W.width → (M : ℕ) ∣ W.width →
    W.upper ≤ arrival → W.upper ≡ arrival [ZMOD (M : ℤ)] →
    upper + (M : ℕ) + 2 * slack ≤ side → gap ≤ slack →
    (∀ p, (source p).start + ((source p).width : ℤ) ≤ W.lower ∧
      (source p).start + ((source p).width : ℤ) ≡ W.lower [ZMOD (M : ℤ)]) →
    (∀ p, (source p).footprint.IsNestedIn A) →
    (∀ p j, (source p).footprint.lower j < (source p).footprint.upper j) →
    (∀ p j, j ≠ (source p).normal →
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (upper : ℤ)) →
    (∀ p q, q ∈ I → ∀ n, Disjoint (L.box (q, n)).finsetCells (source p).footprint.finsetCells) →
    ∃ R : FixedRunParking M movie A (Finset.univ : Finset ν) source J O gap margin,
    ∃ C : LiteralMovieChronology W.lower W.upper M, ∃ hCount : C.count = (Finset.univ : Finset ν).card,
    Nonempty (FixedRunParking.UnaryParkingConnectors (P := P) R C hCount arrival minWidth) ∧
      (∀ p, (R.parked p).footprint.IsNestedIn (L.box (key p, (source p).normal))) ∧
      (∀ p, R.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p) ∧
      (∀ k < C.count, slot ≤ (C.cell k).width) := by
  obtain ⟨transverse, hTransverse, bridges⟩ := FixedRunParking.exists_unaryParkingConnectors hP movie
  refine ⟨transverse, hTransverse, ?_⟩
  intro minWidth slotNeed
  let need := max slotNeed (2 * (minWidth + (M : ℕ)))
  obtain ⟨slot, hSlot, hNeed, hSlotPeriod, clocks⟩ := exists_uniformUnaryParkingChronology M need
  refine ⟨slot, hSlot, (le_max_left _ _).trans hNeed, hSlotPeriod, ?_⟩
  intro ι κ ν _ mesh phase A I J O side gap margin L key source hKey W arrival slack upper
    hPositive hSlots hWPeriod hArrival hPhase hWidth hSlack hEnds hNest hNonempty hTrans hClear
  let pulled := L.pullbackKeys (Finset.univ : Finset ν) key (fun q _ => hKey q)
  let R := pulled.toParking_of_disjoint_sources slack upper source hWidth hSlack
    (fun p _ => hNest p) (fun p _ j hj => (hTrans p j hj).2) (fun p _ => hNonempty p)
    (fun p _ q _ => hClear q (key p) (hKey p) (source p).normal)
  have hFit : ((Fintype.card ν * slot : ℕ) : ℤ) ≤ W.upper - W.lower :=
    (Int.ofNat_le.mpr hSlots).trans_eq W.width_cast
  have hPeriod : W.upper ≡ W.lower [ZMOD (M : ℤ)] := by
    have h := Int.natCast_dvd_natCast.mpr hWPeriod
    rw [W.width_cast] at h
    exact (Int.modEq_iff_dvd.mpr h).symm
  obtain ⟨C, hC, hSlotsWidths, _⟩ := clocks (Fintype.card ν) W.lower W.upper (Or.inl hPositive) hFit hPeriod
  have hCount : C.count = (Finset.univ : Finset ν).card := hC.trans Finset.card_univ.symm
  have hSol := bridges M hM R C hCount arrival minWidth (fun p _ => hEnds p) hArrival hPhase
    (fun k hk => ((le_max_right _ _).trans hNeed).trans (hSlotsWidths k hk))
    (fun p _ j hj => (hTrans p j hj).1)
  refine ⟨R, C, hCount, hSol, ?_, fun _ => rfl, hSlotsWidths⟩
  intro p
  exact (pulled.sourceShift_geometry slack upper source hWidth (fun q _ => hNest q)
    (fun q _ j hj => (hTrans q j hj).2) p (Finset.mem_univ _)).1



end ContinuousRectangleTilings.PreselectedTransverseLanes

end

/-! The cap chart uses the original scheduled run wrappers. Its native
inventory reads back exactly to the actual clipped physical reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)}
  {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
  {movie : Fin 4} {M : ℕ+} {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem actualCap_reserve_readback (g0 B0 G : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (upper : Bool) (height : ℕ) (hHeight : height < g0)
    (hHeightBound : if upper then height ≤ top else height ≤ bottom) :
    let start := if upper then A.upper movie - (height : ℤ) else A.lower movie
    let J := physicalCapInventory I A B movie upper
    let base := projectedLatticeBox A movie
    W.wrappedPhysical ∩ extrudedRegion movie start height base.finsetCells =
      extrudedRegion movie start height (J.biUnion fun p => (projectedLatticeBox (W.physicalBox p) movie).finsetCells) := by
  intro start J base
  have hBands (p : PhysicalRunIndex I kind) :
      A.lower movie + (bottom : ℤ) ≤ (S.band (S.assign p)).lower ∧
        (S.band (S.assign p)).upper ≤ A.upper movie - (top : ℤ) := by
    have hp : S.assign p ∈ S.clusters := by
      rw [← S.order_cover, List.mem_toFinset]
      exact S.assigned p
    have h := S.band_bounds (S.assign p) hp
    exact ⟨h.1, h.2.2.1⟩
  rw [W.wrappedPhysical_eq_footprintBox]
  have hRead := scheduledMovieFootprintBox_cap_readback I A B movie kind S.assign S.band M g0 B0 G bottom top W.expansion
    W.runFootprint hGeom hBands upper height hHeight hHeightBound
  have hProj : (J.biUnion fun p => (projectedLatticeBox (scheduledMovieFootprintBox W.runFootprint p) movie).finsetCells) =
      J.biUnion (fun p => (projectedLatticeBox (W.physicalBox p) movie).finsetCells) := by
    apply Finset.biUnion_congr rfl
    intro p _
    have hBox : scheduledMovieFootprintBox W.runFootprint p = W.physicalBox p := by
      unfold scheduledMovieFootprintBox ScheduledMovieRealization.physicalBox
      split_ifs <;> rfl
    exact congrArg (fun H => (projectedLatticeBox H movie).finsetCells) hBox
  change _ = extrudedRegion movie start height
    (J.biUnion fun p => (projectedLatticeBox (scheduledMovieFootprintBox W.runFootprint p) movie).finsetCells) at hRead
  exact hRead.trans (congrArg (extrudedRegion movie start height) hProj)

end ScheduledMovieRealization

theorem TwoAxisCondition.exists_realizedMixedUpperCapCollars_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (radius : ℤ) (hRadius : 0 ≤ radius) (pad : ℕ) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (g0 B0 G width coarse : ℕ) (space : ℤ),
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    minimum ≤ top → top < g0 → (top : ℤ) ≤ A.upper movie - A.lower movie →
    max minimum (max pad coarse) ≤ width → (M : ℕ) ∣ width → 0 ≤ space →
    space + 2 * radius + (M : ℤ) < (width : ℤ) →
    (6 * coarse + 1) + 2 * (width + 4 * coarse) + 2 * W.expansion ≤ G →
    width + 4 * coarse + W.expansion ≤ G → width + max (4 * coarse) pad ≤ G →
    (∀ j ≠ movie, ((max B0 W.expansion + 2 * (width + 4 * coarse) + 1 : ℕ) : ℤ) ≤ A.upper j - A.lower j) →
    let start := A.upper movie - (top : ℤ)
    let base := projectedLatticeBox A movie
    let J := physicalCapInventory I A B movie true
    let regular := J.filter (fun p => (kind p).isBaseRun = false)
    let runs := J.filter (fun p => (kind p).isBaseRun = true)
    let owners := regular.disjSum runs
    ∃ Q : ι → HalfOpenLatticeBox 3,
      let masks := (owners.biUnion fun p => ((Sum.elim Q Q) p).finsetCells)
      owners.card ≤ I.card ∧
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (base.finsetCells \ masks) = 0 ∧
      extrudedRegion movie start top masks = (W.wrappedPhysical ∩ extrudedRegion movie start top base.finsetCells) ∧
      (∀ p ∈ owners, (Sum.elim Q Q) p = projectedLatticeBox (W.physicalBox ((Sum.elim id id) p)) movie) ∧
      ∃ X : MixedCapCollars P M movie base owners (Sum.elim Q Q) start top pad coarse radius space,
        (∀ p ∈ owners, ∀ j,
          (projectedLatticeBox (B ((Sum.elim id id) p)) movie).lower j - (X.outer p).lower j ≤
            ((width + 4 * coarse + W.expansion : ℕ) : ℤ) ∧
          (X.outer p).upper j - (projectedLatticeBox (B ((Sum.elim id id) p)) movie).upper j ≤
            ((width + 4 * coarse + W.expansion : ℕ) : ℤ)) ∧
        ∀ p (hp : p ∈ runs), (X.collars ⟨.inr p, Finset.inr_mem_disjSum.mpr hp⟩).count = 0 := by
  obtain ⟨minimum, hMin, build⟩ := hP.exists_mixedCapCollars_of_footprints_four M hM movie radius hRadius pad
  refine ⟨minimum, hMin, ?_⟩
  intro ι inst A I B kind bottom top length gap countBound maxWidth expansion a K S W g0 B0 G width coarse space
    hGeom hSep hZero hTop hUpper hWithin hW hPeriod hSpace hWide hSepG hShortG hBoundG hRoom start base J regular runs owners
  have hTopPos := Int.natCast_pos.mpr (hMin.trans_le hTop)
  have hz : A.lower movie ≤ A.upper movie - 1 ∧ A.upper movie - 1 < A.upper movie := by omega
  have hzCap : A.upper movie - (top : ℤ) ≤ A.upper movie - 1 ∧ A.upper movie - 1 < A.upper movie := by omega
  obtain ⟨Q, hRegular, hRun, hCard, hCharge, X, hGrow, hBlank⟩ :=
    build I A B kind S.assign S.band g0 B0 G bottom top W.expansion W.runFootprint (hTop.trans hUpper.le)
      hGeom hSep hZero true top width coarse space (A.upper movie - 1) hTop hUpper hW hPeriod hSpace hWide
      hz hzCap hSepG hShortG hBoundG hRoom
  have same (p : ι ⊕ ι) (hp : p ∈ owners) :
      (Sum.elim Q Q) p = projectedLatticeBox (W.physicalBox ((Sum.elim id id) p)) movie := by
    cases p with
    | inl p =>
      change Q p = projectedLatticeBox (W.physicalBox p) movie
      have h := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)
      rw [show W.physicalBox p = B p by simp [ScheduledMovieRealization.physicalBox, h.2]]
      exact hRegular p (Finset.inl_mem_disjSum.mp hp)
    | inr p =>
      change Q p = projectedLatticeBox (W.physicalBox p) movie
      have h := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hp)
      have hi := ((mem_physicalCapInventory I A B movie true p).mp h.1).1
      rw [show W.physicalBox p = (W.packet ⟨p, hi, h.2⟩).reserve from dif_pos ⟨hi, h.2⟩]
      exact hRun p (Finset.inr_mem_disjSum.mp hp)
  have hInventory : (owners.biUnion fun p => ((Sum.elim Q Q) p).finsetCells) =
      J.biUnion (fun p => (projectedLatticeBox (W.physicalBox p) movie).finsetCells) := by
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hx⟩
      rw [same p hp] at hx
      cases p with
      | inl p => exact ⟨p, (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)).1, hx⟩
      | inr p => exact ⟨p, (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hp)).1, hx⟩
    · rintro ⟨p, hp, hx⟩
      cases h : (kind p).isBaseRun
      · have hp' : Sum.inl p ∈ owners := Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hp, h⟩)
        exact ⟨Sum.inl p, hp', (same _ hp').symm ▸ hx⟩
      · have hp' : Sum.inr p ∈ owners := Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hp, h⟩)
        exact ⟨Sum.inr p, hp', (same _ hp').symm ▸ hx⟩
  refine ⟨Q, hCard, hCharge, ?_, same, X, hGrow, hBlank⟩
  rw [hInventory]
  exact (W.actualCap_reserve_readback g0 B0 G hGeom true top hUpper le_rfl).symm

end ContinuousRectangleTilings

end

/-! Choose the actual upper-cap collar reach after the early physical
minimum and local aperture have been fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)}
  {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
  {movie : Fin 4} {M : ℕ+} {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}







end ContinuousRectangleTilings.ScheduledMovieRealization

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_uniform_realizedUpperCapCollars_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (pad : ℕ) (radius : ℤ) (hRad : 0 ≤ radius) :
    ∃ topFloor : ℕ, 0 < topFloor ∧
    ∀ g0 B0 reserveWidth coarse : ℕ, ∀ space : ℤ, 0 ≤ space →
    ∃ width G L : ℕ, (M : ℕ) ∣ width ∧ g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S),
      topFloor ≤ top → top < g0 → W.expansion = reserveWidth →
      (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
      (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
      finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
      Nonempty (ScheduledMovieRealization.UpperCapCollars W pad coarse width radius space) := by
  obtain ⟨topFloor, hTop, build⟩ := hP.exists_realizedMixedUpperCapCollars_four M hM movie radius hRad pad
  refine ⟨topFloor, hTop, ?_⟩
  intro g0 B0 reserveWidth coarse space hSpace
  let demand := (space + 2 * radius + (M : ℤ)).toNat
  let width := (demand + topFloor + pad + coarse + 1) * (M : ℕ)
  let G := max g0 ((6 * coarse + 1) + 2 * (width + 4 * coarse) + 2 * reserveWidth + pad)
  let L := max (g0 + 1) (max B0 reserveWidth + 2 * (width + 4 * coarse) + 1)
  have hWidth : demand + topFloor + pad + coarse + 1 ≤ width :=
    Nat.le_mul_of_pos_right _ M.pos
  have hWidthD : (M : ℕ) ∣ width := dvd_mul_left _ _
  refine ⟨width, G, L, hWidthD, le_max_left _ _, Nat.zero_lt_succ _ |>.trans_le (le_max_left _ _), ?_⟩
  intro ι inst A I B kind bottom top length gap countBound maxWidth expansion a K S W hFloor hG0 hExp hLarge hGeom hSep hZero
  have hGap : (6 * coarse + 1) + 2 * (width + 4 * coarse) + 2 * reserveWidth + pad ≤ G := le_max_right _ _
  have hSpace' : 0 ≤ space + 2 * radius + (M : ℤ) := by positivity
  have hDemand : (demand : ℤ) = space + 2 * radius + (M : ℤ) :=
    Int.toNat_of_nonneg hSpace'
  have hWide : space + 2 * radius + (M : ℤ) < (width : ℤ) := by
    rw [← hDemand]
    exact Int.ofNat_lt.mpr (by omega)
  have hCap : (top : ℤ) ≤ A.upper movie - A.lower movie := by
    have hN : g0 + 1 ≤ L := le_max_left _ _
    exact (Int.ofNat_le.mpr (show top ≤ L by omega)).trans (hLarge movie)
  have hRoom : ∀ j ≠ movie, ((max B0 W.expansion + 2 * (width + 4 * coarse) + 1 : ℕ) : ℤ) ≤ A.upper j - A.lower j := by
    rw [hExp]
    exact fun j _ => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hLarge j)
  obtain ⟨Q, hN, hNeutral, hRead, hOwner, X, hGrow, hBlank⟩ := build W g0 B0 G width coarse space
    hGeom hSep hZero hFloor hG0 hCap (by omega) hWidthD hSpace hWide
    (by rw [hExp]; omega) (by rw [hExp]; omega) (by omega) hRoom
  exact ⟨⟨Sum.elim Q Q, hN, hOwner, hNeutral, hRead, X, hGrow,
    fun p hp => hBlank p (Finset.inr_mem_disjSum.mp hp)⟩⟩

end ContinuousRectangleTilings

end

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















end UpperCapLookahead
end ScheduledMovieRealization

theorem TwoAxisCondition.exists_realizedUpperCapLookahead_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) {pad coarse capWidth : ℕ} {radius space : ℤ}
      (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      (R : UpperCapRecodingWindow S) (g0 B0 G width regularReach : ℕ)
      (regularGuard : ι → HalfOpenLatticeBox 3),
    0 < bottom → 0 < top → 0 < g0 → cutoff ≤ top → 0 ≤ space →
    (M : ℕ) ∣ width → max cutoff (max pad coarse) ≤ width → 2 * space ≤ (width : ℤ) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    (∀ p ∈ capLookaheadInventory I A B movie R.crossing true, (kind p).isBaseRun = false →
      (regularGuard p).IsNestedIn (projectedLatticeBox A movie) ∧
      (projectedLatticeBox (B p) movie).IsNestedIn (regularGuard p) ∧
      ∀ j, (projectedLatticeBox (B p) movie).lower j - (regularGuard p).lower j ≤ (regularReach : ℤ) ∧
        (regularGuard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (regularReach : ℤ)) →
    regularReach + width + (M : ℕ) + 4 * coarse ≤ G → width + 4 * coarse + W.expansion ≤ G →
    (∀ j ≠ movie, ((B0 + 2 * (regularReach + width) + (M : ℕ) : ℕ) : ℤ) < A.upper j - A.lower j) →
    (∀ j ≠ movie, ((W.expansion + 2 * (width + 4 * coarse) : ℕ) : ℤ) < A.upper j - A.lower j) →
    maxWidth + S.recodingHeight + bottom + top ≤ G →
    let reach := max (B0 + 2 * (regularReach + width) + (M : ℕ)) (W.expansion + width + 4 * coarse)
    (6 * (coarse : ℤ) + 1) + max (((capWidth + 4 * coarse + W.expansion : ℕ)) : ℤ) (reach : ℤ) + (reach : ℤ) ≤ (G : ℤ) →
    Nonempty (ScheduledMovieRealization.UpperCapLookahead X R regularGuard width reach) := by
  classical
  obtain ⟨cutoff, append⟩ := hP.exists_appendScheduledCapLookahead_four M hM
  refine ⟨cutoff, ?_⟩
  intro ι inst A I B movie kind bottom top length gap countBound maxWidth expansion a K S W pad coarse capWidth radius space X R
    g0 B0 G width regularReach regularGuard hBottom hTop hg0 hHeight hSpace hPeriod hWidth hSpaceWidth hGeom hSep hRegular
    hRegularG hRunG hRegularRoom hRunRoom hMovieG reach hGuardG
  classical
  letI : DecidableEq ι := inst
  obtain ⟨guard, E, hReg, hRun, hExtent⟩ := exists_scheduled_capLookaheadExtents_of_footprints I A B movie kind S.assign S.band
    R.crossing true M g0 B0 G bottom top W.expansion width (4 * coarse) regularReach W.runFootprint hGeom regularGuard
    (fun p hp hr => ⟨(hRegular p hp hr).1, (hRegular p hp hr).2.2⟩) hPeriod hRegularG hRunG hRegularRoom hRunRoom
  have hPositive (p : ι) (hp : p ∈ I) : (B p).lower movie < (B p).upper movie := by
    have h := (hGeom p hp).minimum_width movie
    have hg := Int.ofNat_lt.mpr hg0
    omega
  have hBand : ((R.crossing.width + bottom + top : ℕ) : ℤ) ≤ (G : ℤ) :=
    Int.ofNat_le.mpr ((Nat.add_le_add_right (Nat.add_le_add_right R.crossing_width_le bottom) top).trans hMovieG)
  obtain ⟨F₀, Y, hMask, hActive, hLook, hNone, hActiveCount⟩ := append I A B movie bottom top R.crossing true hBottom hTop rfl hPositive
    (A.upper movie - (top : ℤ)) top pad coarse width reach radius space (G : ℤ)
    (((capWidth + 4 * coarse + W.expansion : ℕ)) : ℤ) hHeight hSpace hWidth hSpaceWidth hBand hGuardG hSep
    W.upperCapOwners (Sum.elim id id) X.footprint X.chart (fun p hp => W.upperCapOwners_mem p hp) X.growth guard E hExtent
  refine ⟨⟨guard, E, F₀, hReg, hRun, ?_, hExtent, Y, hMask, hActive, hLook, hNone, hActiveCount⟩⟩
  intro p hp
  have hI : p ∈ I := by
    classical
    letI : DecidableEq ι := fun a b => Classical.propDecidable (a = b)
    exact Finset.mem_of_mem_filter p (Finset.mem_sdiff.mp hp).1
  cases hr : (kind p).isBaseRun
  · rw [hReg p hp hr, show W.physicalBox p = B p by simp [ScheduledMovieRealization.physicalBox, hr]]
    exact (hRegular p hp hr).2.1
  · rw [hRun p hp hI hr]
    have hBox : W.physicalBox p = (W.runFootprint ⟨p, hI, hr⟩).reserve := dif_pos ⟨hI, hr⟩
    rw [hBox]
    exact fun j => ⟨le_rfl, ((W.runFootprint ⟨p, hI, hr⟩).geometry.projected_nested j).2.1, le_rfl⟩

theorem TwoAxisCondition.exists_uniformRealizedUpperCapLookahead_beforeTop_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ,
    ∀ g0 B0 pad coarse capWidth regularReach reserveWidth maxWidth recodingHeight bottom topBound : ℕ,
    ∀ radius space : ℤ, 0 ≤ space →
    ∃ width G L : ℕ, (M : ℕ) ∣ width ∧ 2 * space ≤ (width : ℤ) ∧ g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {kind : ι → DirectionalHoleKind movie}
      {top length gap countBound expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S)
      (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      (R : UpperCapRecodingWindow S) (regularGuard : ι → HalfOpenLatticeBox 3),
    W.expansion = reserveWidth → S.recodingHeight = recodingHeight →
    0 < bottom → 0 < top → 0 < g0 → cutoff ≤ top → top ≤ topBound →
    (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    (∀ p ∈ capLookaheadInventory I A B movie R.crossing true, (kind p).isBaseRun = false →
      (regularGuard p).IsNestedIn (projectedLatticeBox A movie) ∧
      (projectedLatticeBox (B p) movie).IsNestedIn (regularGuard p) ∧
      ∀ j, (projectedLatticeBox (B p) movie).lower j - (regularGuard p).lower j ≤ (regularReach : ℤ) ∧
        (regularGuard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (regularReach : ℤ)) →
    Nonempty (ScheduledMovieRealization.UpperCapLookahead X R regularGuard width
      (max (B0 + 2 * (regularReach + width) + (M : ℕ)) (W.expansion + width + 4 * coarse))) := by
  obtain ⟨cutoff, build⟩ := hP.exists_realizedUpperCapLookahead_four M hM
  refine ⟨cutoff, ?_⟩
  intro g0 B0 pad coarse capWidth regularReach reserveWidth maxWidth recodingHeight bottom topBound radius space hSpace
  let demand := max cutoff (max pad coarse) + (2 * space).toNat + 1
  let width := demand * (M : ℕ)
  let reach := max (B0 + 2 * (regularReach + width) + (M : ℕ)) (reserveWidth + width + 4 * coarse)
  let guardNeed := (6 * coarse + 1) + max (capWidth + 4 * coarse + reserveWidth) reach + reach
  let G := max g0 (max (regularReach + width + (M : ℕ) + 4 * coarse)
    (max (width + 4 * coarse + reserveWidth) (max (maxWidth + recodingHeight + bottom + topBound) guardNeed)))
  let L := max (B0 + 2 * (regularReach + width) + (M : ℕ)) (reserveWidth + 2 * (width + 4 * coarse)) + 1
  have hd : demand ≤ width := Nat.le_mul_of_pos_right _ M.pos
  have hWidth : max cutoff (max pad coarse) ≤ width := by dsimp only [demand] at hd; omega
  have hSpaceN : ((2 * space).toNat : ℤ) = 2 * space := Int.toNat_of_nonneg (by positivity)
  have hSpaceW : 2 * space ≤ (width : ℤ) := by
    have hn : (2 * space).toNat ≤ width := by dsimp only [demand] at hd; omega
    rw [← hSpaceN]
    exact Int.ofNat_le.mpr hn
  have hRegularG : regularReach + width + (M : ℕ) + 4 * coarse ≤ G :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hRunG : width + 4 * coarse + reserveWidth ≤ G :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMovieG : maxWidth + recodingHeight + bottom + topBound ≤ G :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hGuardG : guardNeed ≤ G :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨width, G, L, dvd_mul_left _ _, hSpaceW, le_max_left _ _, by dsimp only [L]; omega, ?_⟩
  intro ι inst A I B movie kind top length gap countBound expansion a K S W X R regularGuard hExp hRecoding
    hBottom hTop hg0 hHeight hTopBound hLarge hGeom hSep hRegular
  have hRegularRoom (j : Fin 4) (_ : j ≠ movie) :
      ((B0 + 2 * (regularReach + width) + (M : ℕ) : ℕ) : ℤ) < A.upper j - A.lower j :=
    (Int.ofNat_lt.mpr ((le_max_left _ _).trans_lt (Nat.lt_succ_self _))).trans_le (hLarge j)
  have hRunRoom (j : Fin 4) (_ : j ≠ movie) :
      ((W.expansion + 2 * (width + 4 * coarse) : ℕ) : ℤ) < A.upper j - A.lower j := by
    rw [hExp]
    exact (Int.ofNat_lt.mpr ((le_max_right _ _).trans_lt (Nat.lt_succ_self _))).trans_le (hLarge j)
  apply build W X R g0 B0 G width regularReach regularGuard hBottom hTop hg0 hHeight hSpace
    (dvd_mul_left _ _) hWidth hSpaceW hGeom hSep hRegular hRegularG (by rw [hExp]; exact hRunG)
    hRegularRoom hRunRoom (by rw [hRecoding]; exact (Nat.add_le_add_left hTopBound _).trans hMovieG)
  rw [hExp]
  exact_mod_cast hGuardG

theorem TwoAxisCondition.exists_uniformRealizedUpperCapLookahead_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ,
    ∀ g0 B0 pad coarse capWidth regularReach reserveWidth maxWidth recodingHeight bottom top : ℕ,
    ∀ radius space : ℤ, 0 ≤ space →
    ∃ width G L : ℕ, (M : ℕ) ∣ width ∧ g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {kind : ι → DirectionalHoleKind movie}
      {length gap countBound expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S)
      (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      (R : UpperCapRecodingWindow S) (regularGuard : ι → HalfOpenLatticeBox 3),
    W.expansion = reserveWidth → S.recodingHeight = recodingHeight →
    0 < bottom → 0 < top → 0 < g0 → cutoff ≤ top →
    (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    (∀ p ∈ capLookaheadInventory I A B movie R.crossing true, (kind p).isBaseRun = false →
      (regularGuard p).IsNestedIn (projectedLatticeBox A movie) ∧
      (projectedLatticeBox (B p) movie).IsNestedIn (regularGuard p) ∧
      ∀ j, (projectedLatticeBox (B p) movie).lower j - (regularGuard p).lower j ≤ (regularReach : ℤ) ∧
        (regularGuard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (regularReach : ℤ)) →
    Nonempty (ScheduledMovieRealization.UpperCapLookahead X R regularGuard width
      (max (B0 + 2 * (regularReach + width) + (M : ℕ)) (W.expansion + width + 4 * coarse))) := by
  obtain ⟨cutoff, select⟩ := hP.exists_uniformRealizedUpperCapLookahead_beforeTop_four M hM
  refine ⟨cutoff, ?_⟩
  intro g0 B0 pad coarse capWidth regularReach reserveWidth maxWidth recodingHeight bottom top radius space hSpace
  obtain ⟨width, G, L, hPeriod, _, hG, hL, select⟩ := select g0 B0 pad coarse capWidth regularReach reserveWidth
    maxWidth recodingHeight bottom top radius space hSpace
  refine ⟨width, G, L, hPeriod, hG, hL, ?_⟩
  intro ι inst A I B movie kind _ _ _ _ _ _ S W X R regularGuard hExp hRecoding hBottom hTop hg0 hHeight
    hLarge hGeom hSep hRegular
  exact select W X R regularGuard hExp hRecoding hBottom hTop hg0 hHeight le_rfl hLarge hGeom hSep hRegular

end ContinuousRectangleTilings

end

/-! Contracts of the independently compiled stages used by the single
cap startup budget. Each contract names the actual local data it consumes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

















theorem ActualCapPositiveParkingCompilerWithFixed.withoutFixed (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (minimumPort minimumPhysical C₀ rawBound minWidth pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room : ℕ) :
    ActualCapPositiveParkingCompilerWithFixed P M movie minimumPort minimumPhysical C₀ rawBound minWidth pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room →
      ActualCapPositiveParkingCompiler P M movie minimumPort minimumPhysical C₀ rawBound minWidth pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room := by
  intro solve
  intro ι κ A I source J obstacle gap margin start finish F C hCount E residue active physical scale held
    hMargin hGap hSome hCounts hNativeCount hActive hRod hContact hPortWide hPair hSourceRaw
    hSlots hHeight hHeldHeight hRoom' hNest hSize hWall hNativePair hRead hDis hZero
  obtain ⟨p, _⟩ := hSome
  let fixed : Finset κ := ∅
  let emptyClip : κ → PeriodicMovieClip M movie := fun _ => source p
  have hTile := solve F C hCount E residue active physical held fixed emptyClip id
    hMargin hGap (by simpa only [fixed, Finset.card_empty, Nat.add_zero] using hCounts) hNativeCount hActive
    hRod hContact hPortWide hPair hSourceRaw
    (fun u hu => (Finset.notMem_empty u hu).elim) (fun u hu => (Finset.notMem_empty u hu).elim)
    (fun u hu => (Finset.notMem_empty u hu).elim) (fun u hu => (Finset.notMem_empty u hu).elim)
    (fun u hu => (Finset.notMem_empty u hu).elim)
    hSlots hHeight hHeldHeight hRoom' hNest hSize hWall hNativePair hRead hDis
    (by simpa only [fixed, Finset.biUnion_empty, Finset.union_empty] using hZero)
  simpa only [fixed, Finset.biUnion_empty, Finset.union_empty] using hTile



theorem ActualCapEmitterFarCompiler.withoutFar
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {aperture pad : ℕ} {guard : ℤ}
    {capHeight : ℕ} {radius : ℤ} {scale capCount coarse arrayBound portBound arrayGap : ℕ} {space : ℤ} {roomFloor : ℕ}
    (emit : ActualCapEmitterFarCompiler P M movie aperture pad guard capHeight radius scale capCount
      coarse arrayBound portBound arrayGap space pad roomFloor) :
    ActualCapEmitterCompiler P M movie aperture pad guard capHeight radius scale capCount
      coarse arrayBound portBound arrayGap space roomFloor := by
  intro ι κ ζ _ A I B kind bottom top length gap countBound maxWidth expansion a K S W T capWidth X
    regularGuard lookWidth lookReach Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
    base tag n e row col hCount hSide hRoom hTop hRead hOld hOldZero hBankZero hOuter hBase hSpan hClear
  have hSpan' (j) : 2 * (pad : ℤ) + 2 * ((max pad pad : ℕ) : ℤ) + (M : ℤ) ≤ base.upper j - base.lower j := by
    simp only [max_self]
    have h := hSpan j
    omega
  have hFar (q : ↥(Y.owners.disjSum bank)) (p : Fin (C.collars q).count) :
      let j := (C.collars q).normal p
      (pad : ℤ) ≤ ((C.collars q).box p).lower j - base.lower j ∨
        (pad : ℤ) ≤ base.upper j - ((C.collars q).box p).upper j := by
    intro j
    have h := (C.port_wall q p).1
    exact Or.inl (by change base.lower j + (pad : ℤ) ≤ ((C.collars q).box p).lower j at h; omega)
  obtain ⟨Z, hMachine, hPos, hHeld, hPair, hOldNew, hBank, _⟩ :=
    emit W T X Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
      hCount hSide hRoom hTop hRead hOld hOldZero hBankZero hOuter hBase (Or.inl le_rfl) hSpan' hFar hClear
  exact ⟨Z, hMachine, hPos, hHeld, hPair, hOldNew, hBank⟩
end ContinuousRectangleTilings

end

/-! Choose the early source dimensions and cap height before the physical
minimum and run bound. Choose the recoding time from the port counts,
then select the positive collar's guards and geometric room sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ActualCapStartupScalars

variable {M : ℕ+} (E : ActualCapStartupScalars M)









end ActualCapStartupScalars



namespace ActualCapLateScalars

variable {M : ℕ+} (L : ActualCapLateScalars M)















end ActualCapLateScalars

theorem TwoAxisCondition.exists_actualCapStartupScalars_unaryFirst_withPadFloor_four_p2mProof_2ae247828812 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ transverse minimumPort minimumPhysical rodMinimum : ℕ,
    0 < transverse ∧ 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < rodMinimum ∧ rodMinimum ≤ (M : ℕ) ∧
    ∀ apertureFloor phasePadFloor : ℕ,
    ∃ aperture phasePad : ℕ, 0 < aperture ∧ apertureFloor ≤ aperture ∧ phasePadFloor ≤ phasePad ∧
    ∀ otherRawWidth terminalFloor guardFloor emitPadFloor : ℕ,
    ∃ E : ActualCapStartupScalars M,
      E.transverse = transverse ∧ E.minimumPort = minimumPort ∧ E.minimumPhysical = minimumPhysical ∧
      E.rodMinimum = rodMinimum ∧ E.aperture = aperture ∧ E.phasePad = phasePad ∧
      E.minWidth = max minimumPort terminalFloor ∧ E.rawBound = max otherRawWidth (aperture + (M : ℕ)) ∧
      0 < E.aperture ∧ 0 < E.minimumPhysical ∧ 0 < E.scaleMinimum ∧ 0 < E.radius ∧
      0 < E.topFloor ∧ E.transverse ≤ E.aperture ∧ E.minimumPort ≤ E.aperture ∧
      E.rodMinimum ≤ E.aperture ∧ E.rodMinimum ≤ (M : ℕ) ∧
      apertureFloor ≤ E.aperture ∧ otherRawWidth ≤ E.rawBound ∧ E.aperture + (M : ℕ) ≤ E.rawBound ∧
      E.minimumPort ≤ E.minWidth ∧ terminalFloor ≤ E.minWidth ∧ phasePadFloor ≤ E.phasePad ∧
      max E.aperture (max E.clearance (E.phasePad + (M : ℕ))) ≤ E.capPad ∧
      emitPadFloor ≤ E.capPad ∧ E.phasePad + (M : ℕ) ≤ E.clearance ∧
      max guardFloor (max E.clearance E.separation) ≤ E.capGuard ∧
      0 < E.slot ∧ (M : ℕ) ∣ E.slot ∧ E.slotNeed ≤ E.slot ∧ (M : ℕ) ≤ E.slotNeed ∧
      ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse ∧
      ActualCapNativeColumnCompiler P M movie E.capPad E.radius E.nativeTop ∧
      ActualCapLookaheadCompiler P M E.lookaheadTop ∧
      ActualCapAttachedChartCompiler P M E.attachedTop ∧
      ActualCapStandaloneChartCompiler P M E.standaloneTop ∧
      ∀ scale, E.scaleMinimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
      ∀ capCount, ∃ coarse arrayBound portBound : ℕ, 0 < coarse ∧
      ∀ physicalBound nativeCount sourceCount : ℕ,
      ∃ nativeGuard sourceGap positiveRoom : ℕ, 0 < nativeGuard ∧ 0 < sourceGap ∧ 0 < positiveRoom ∧
      ∀ requestedGap requestedSpace : ℕ,
      ∃ L : ActualCapLateScalars M,
        L.nativeGuard = nativeGuard ∧ L.sourceGap = sourceGap ∧ L.positiveRoom = positiveRoom ∧
        0 < L.nativeGuard ∧ 0 < L.sourceGap ∧ 0 < L.positiveRoom ∧
        requestedGap ≤ L.arrayGap ∧ L.nativeGuard ≤ L.arrayGap ∧
        requestedSpace ≤ L.space ∧ L.sourceGap ≤ L.space ∧
        L.space ≤ L.eventPadding ∧ (M : ℕ) ∣ L.eventPadding ∧
        ActualCapEmitterCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
          scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) L.roomFloor ∧
        ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ActualCapPositiveParkingCompilerWithFixed P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ∀ far : ℕ, E.capPad ≤ far → ∃ roomFloor : ℕ,
          ActualCapEmitterFarCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
            scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) far roomFloor := by
  obtain ⟨threshold, hThreshold, positive⟩ := hP.exists_uniform_positiveTimedNativeBatch_withClearance_four movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hTM
  obtain ⟨transverse, hTransverse, timed⟩ := PreselectedTransverseLanes.exists_uniform_timedBatchParking_earlyTransverse_four hP M movie hM
  obtain ⟨minimumPort, minimumPhysical, rodMinimum, hPort, hPhys, hRodPos, hRod, positive⟩ := positive M hM hTM
  refine ⟨transverse, minimumPort, minimumPhysical, rodMinimum, hTransverse, hPort, hPhys, hRodPos, hRod, ?_⟩
  intro apertureFloor phasePadFloor
  let floor := max apertureFloor (max transverse (max minimumPort rodMinimum))
  obtain ⟨aperture, hAperture, hFloor, emit⟩ :=
    hP.exists_guarded_realizedUpperCap_avoidingProtectedRooms_far_four M hM movie floor
  let workingScale := 1 + minimumPhysical * (M : ℕ)
  have hWorking : minimumPhysical ≤ workingScale := by
    have h := Nat.le_mul_of_pos_right minimumPhysical M.pos
    dsimp only [workingScale]
    omega
  have hWorkingPhase : Nat.ModEq (M : ℕ) workingScale 1 := by
    unfold Nat.ModEq workingScale
    simp [Nat.add_mod]
  obtain ⟨minimumPad, _, positive⟩ := positive workingScale hWorking hWorkingPhase
  let phasePad := max minimumPad phasePadFloor
  refine ⟨aperture, phasePad, hAperture, (le_max_left _ _).trans hFloor, le_max_right _ _, ?_⟩
  intro otherRawWidth terminalFloor guardFloor emitPadFloor
  let minWidth := max minimumPort terminalFloor
  let rawBound := max otherRawWidth (aperture + (M : ℕ))
  obtain ⟨clearance, separation, slotNeed, hSlotMin, hPadClear, positive⟩ :=
    positive rawBound minWidth phasePad (le_max_left _ _) (le_max_left _ _)
  obtain ⟨slot, hSlot, hSlotNeed, hSlotPeriod, timed⟩ := timed minWidth slotNeed
  let capPad := max emitPadFloor (max aperture (max clearance (phasePad + (M : ℕ))))
  let capGuard := max guardFloor (max clearance separation)
  obtain ⟨scaleMinimum, emitterTop, radius, hScale, hRadius, emit⟩ :=
    emit capPad (hAperture.trans_le ((le_max_left _ _).trans (le_max_right _ _))) (capGuard : ℤ) (Int.natCast_nonneg _)
  obtain ⟨nativeTop, hNativeTop, native⟩ :=
    hP.exists_uniform_realizedUpperCapCollars_four M hM movie capPad radius hRadius.le
  obtain ⟨lookaheadTop, lookahead⟩ := hP.exists_uniformRealizedUpperCapLookahead_four M hM
  obtain ⟨attachedTop, attached⟩ := hP.exists_capReservations_forAttachedEvent_four M hM
  obtain ⟨standaloneTop, standalone⟩ := PreselectedTransverseLanes.exists_capWithFixedParkingBank_four hP M hM
  let E : ActualCapStartupScalars M := ⟨transverse, minimumPort, minimumPhysical, rodMinimum,
    aperture, rawBound, minWidth, phasePad, clearance, separation, slotNeed, slot, capPad, capGuard, radius,
    scaleMinimum, emitterTop, nativeTop, lookaheadTop, attachedTop, standaloneTop⟩
  have hf (q : ℕ) (hq : q ≤ floor) : q ≤ aperture := hq.trans hFloor
  refine ⟨E, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hAperture, hPhys, hScale, hRadius, ?_, ?_, ?_, ?_, hRod, hf _ (le_max_left _ _),
    le_max_left _ _, le_max_right _ _, le_max_left _ _, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, le_max_left _ _, hPadClear, le_rfl, hSlot, hSlotPeriod, hSlotNeed, hSlotMin, timed, native, lookahead, attached, standalone, ?_⟩
  · exact hNativeTop.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  · exact hf _ ((le_max_left _ _).trans (le_max_right _ _))
  · exact hf _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact hf _ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  intro scale hScale' hPhase capCount
  obtain ⟨coarse, arrayBound, portBound, hCoarse, emit⟩ := emit scale hScale' hPhase capCount
  refine ⟨coarse, arrayBound, portBound, hCoarse, ?_⟩
  intro physicalBound nativeCount sourceCount
  obtain ⟨nativeGuard, sourceGap, positiveRoom, hNative, hSource, hRoom, positive⟩ :=
    positive physicalBound nativeCount sourceCount
  refine ⟨nativeGuard, sourceGap, positiveRoom, hNative, hSource, hRoom, ?_⟩
  intro requestedGap requestedSpace
  let arrayGap := max requestedGap nativeGuard
  let space := max requestedSpace sourceGap
  let eventPadding := space * (M : ℕ)
  have lateEmitter := emit arrayGap (space : ℤ) (Int.natCast_nonneg _)
  obtain ⟨roomFloor, noFar⟩ := lateEmitter capPad le_rfl
  let L : ActualCapLateScalars M := ⟨nativeGuard, sourceGap, positiveRoom, arrayGap, space, eventPadding, roomFloor⟩
  have hEmitter : ActualCapEmitterFarCompiler P M movie aperture capPad (capGuard : ℤ) emitterTop radius
      scale capCount coarse arrayBound portBound arrayGap (space : ℤ) capPad roomFloor := noFar
  have hFixed : ActualCapPositiveParkingCompilerWithFixed P M movie minimumPort minimumPhysical rodMinimum rawBound
      minWidth phasePad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap
      positiveRoom := positive
  have hEmpty : ActualCapPositiveParkingCompiler P M movie minimumPort minimumPhysical rodMinimum rawBound
      minWidth phasePad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap
      positiveRoom :=
    ActualCapPositiveParkingCompilerWithFixed.withoutFixed P M movie minimumPort minimumPhysical
      rodMinimum rawBound minWidth phasePad clearance separation slotNeed physicalBound nativeCount sourceCount
      nativeGuard sourceGap positiveRoom hFixed
  exact ⟨L, rfl, rfl, rfl, hNative, hSource, hRoom, le_max_left _ _, le_max_right _ _, le_max_left _ _, le_max_right _ _,
    Nat.le_mul_of_pos_right _ M.pos, dvd_mul_left _ _, hEmitter.withoutFar, hEmpty, hFixed, lateEmitter⟩











end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_actualCapStartupScalars_unaryFirst_withPadFloor_four_p2mProof_2ae247828812 := @ContinuousRectangleTilings.TwoAxisCondition.exists_actualCapStartupScalars_unaryFirst_withPadFloor_four_p2mProof_2ae247828812
