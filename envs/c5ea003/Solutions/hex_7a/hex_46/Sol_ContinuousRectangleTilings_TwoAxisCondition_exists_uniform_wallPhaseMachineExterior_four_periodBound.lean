-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_wallPhaseMachineExterior_four_periodBound
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:18:00.340714+00:00
-- url     : https://prove2.me/submissions/1894ba8b-f8ee-49d2-beea-8f6215b2a13b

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
import Mathlib.Data.Finset.Sort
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
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_9d.hex_e2.Def_RectangleTilingsSpatialArrayStages
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_86.hex_5d.Def_RectangleTilingsWallPhaseStationaryEnclosure
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_df.hex_b8.Def_RectangleTilingsOrdinaryStationaryEnclosures
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_13.hex_2c.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveWallPhaseStationaryFill_three_periodBound

/-! The exact continuing lanes on any collector slot can be held as
stationary physical holes without changing the projected charge. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace ContinuousRectangleTilings

open ProjectedArray

theorem PeriodicMovieClip.footprint_charge_zero {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (C : PeriodicMovieClip M movie) (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    finiteRegionCharge (deleteAxisPalette P movie) C.footprint.finsetCells = 0 := by
  have hSides (Q : Box 3) (hQ : Q ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (Q j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hQ
    exact hM R hR (movie.succAbove j)
  exact (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hSides C.footprint
    C.ordered C.normal C.periodic

namespace StraightMovieBridge



end StraightMovieBridge
end ContinuousRectangleTilings

/-! Positively extend a machine with its original parked run lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

/-- Construct the projected tiling of a machine birth/death exterior
around actual stationary bounded physical holes and actual parked
periodic lanes. The selected machine and every parked footprint are
held literally; all temporary wall-phase collars are restored. -/
theorem TwoAxisCondition.exists_uniform_wallPhaseMachineExterior_four_periodBound_p2mProof_216b41d5cc71 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧
    ∀ laneCount oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {V ι κ : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (lanes : V → PeriodicMovieClip M movie)
      (I : Finset ι) (old : ι → HalfOpenLatticeBox 3) (J : Finset κ) (obs : κ → HalfOpenLatticeBox 3)
      (events side width depth margin outerMargin guard : ℕ)
      (G : SharedMovieEndpointGrid M events B J obs side width depth margin outerMargin guard)
      (_phase : Site 3) (mesh reach bound : ℕ),
    let grow := max (4 * mesh) (reach + 2 * mesh)
    let physical := I.biUnion fun p => (old p).finsetCells
    let parked := Finset.univ.biUnion fun q => (lanes q).footprint.finsetCells
    Fintype.card V ≤ laneCount → I.card ≤ oldCount →
    max minimum (max fat clearance) ≤ mesh → (M : ℕ) ∣ mesh → bound + minimum ≤ reach →
    fat ≤ reach → 2 * fat + (M : ℕ) ≤ mesh →
    (∀ j, 2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ) ≤ B.upper j - B.lower j) →
    (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < B.upper j - B.lower j) →
    (∀ j, (bound : ℤ) + 2 * (grow : ℤ) < B.upper j - B.lower j) →
    minimum ≤ width → minimum ≤ depth → 4 * mesh ≤ outerMargin →
    ((M : ℕ) + 1) * width ≤ bound → depth ≤ bound →
    2 * grow + 1 ≤ guard → 4 * mesh + grow + 1 ≤ guard →
    (∀ p, ∃ q ∈ J, obs q = (lanes p).footprint) →
    (∀ p ∈ I, ∃ q ∈ J, obs q = old p) →
    (∀ p, (lanes p).footprint.IsNestedIn B) →
    (∀ p j, (minimum : ℤ) ≤ (lanes p).footprint.upper j - (lanes p).footprint.lower j) →
    (∀ p j, ((lanes p).footprint.lower j = B.lower j ∨ (minimum : ℤ) ≤ (lanes p).footprint.lower j - B.lower j) ∧
      ((lanes p).footprint.upper j = B.upper j ∨ (minimum : ℤ) ≤ B.upper j - (lanes p).footprint.upper j)) →
    (∀ p j, j ≠ (lanes p).normal → (lanes p).footprint.upper j - (lanes p).footprint.lower j ≤ (bound : ℤ)) →
    (∀ p, ∃ helper : Fin 3, helper ≠ (lanes p).normal ∧
      ((lanes p).footprint.lower helper = B.lower helper ∨
        4 * (mesh : ℤ) ≤ (lanes p).footprint.lower helper - B.lower helper) ∧
      ((lanes p).footprint.upper helper = B.upper helper ∨
        4 * (mesh : ℤ) ≤ B.upper helper - (lanes p).footprint.upper helper)) →
    (Pairwise fun p q => (lanes p).footprint.SeparatedBy (lanes q).footprint (2 * (grow : ℤ) + 1)) →
    (∀ p ∈ I, (old p).IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
      (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ I, ∀ j, ((old p).lower j = B.lower j ∨ (clearance : ℤ) ≤ (old p).lower j - B.lower j) ∧
      ((old p).upper j = B.upper j ∨ (clearance : ℤ) ≤ B.upper j - (old p).upper j)) →
    ((I : Set ι).Pairwise fun p q => (old p).SeparatedBy (old q) (8 * (mesh : ℤ) + 1)) →
    (∀ p ∈ I, ∀ q, (old p).SeparatedBy (lanes q).footprint (4 * (mesh : ℤ) + (grow : ℤ) + 1)) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (B.finsetCells \ physical) = 0 →
    (physical ∪ parked) ⊆ B.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (B.finsetCells \ ((physical ∪ parked) ∪ G.machine.finsetCells)) := by
  let Q := ContinuousRectangleTilings.deleteAxisPalette P movie
  obtain ⟨D, hD, init⟩ := (hP.deleteAxisPalette movie).exists_positiveWallPhaseStationaryFill_three_periodBound
  refine ⟨D, hD, fun M hM hMD => ?_⟩
  have hSides (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  obtain ⟨minimum, hMinimum, hMinimumPeriod, init⟩ := init M hSides hMD
  refine ⟨minimum, hMinimum, hMinimumPeriod, fun laneCount oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := init (laneCount + 1) oldCount oldBound
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro V ι κ _ B lanes I old J obs events side width depth margin outerMargin guard G
    phase mesh reach bound grow physical parked hCount hOldCount hMesh hMP hReach hF hCapacity hWalls
    hWide hRoom hMinW hMinD hMargin hBoundW hBoundD hGuardPair hGuardOld hObsLane hObsOld hLaneNest
    hLaneSize hLaneWall hLaneShort hLaneHelp hPair hOldNest hOldSize hOldWall hOldPair hOldLane hZero
  let room := G.machine
  let raw : V ⊕ Unit → HalfOpenLatticeBox 3 := Sum.elim (fun p => (lanes p).footprint) (fun _ => room)
  have hMSize (j : Fin 3) : (minimum : ℤ) ≤ room.upper j - room.lower j ∧
      room.upper j - room.lower j ≤ (bound : ℤ) := by
    by_cases hj : j = 2
    · subst j
      rw [G.depthSize]
      exact ⟨Int.ofNat_le.mpr hMinD, Int.ofNat_le.mpr hBoundD⟩
    · have hu := G.lateralSize j hj
      change room.upper j = room.lower j + _ at hu
      rw [hu, add_sub_cancel_left, ← Nat.cast_mul]
      exact ⟨Int.ofNat_le.mpr (hMinW.trans (Nat.le_mul_of_pos_left width (Nat.succ_pos _))),
        Int.ofNat_le.mpr hBoundW⟩
  have hWallGap : (minimum : ℤ) ≤ (outerMargin : ℤ) :=
    Int.ofNat_le.mpr (((le_max_left _ _).trans hMesh).trans (by omega))
  have hActualWall (j : Fin 3) : (outerMargin : ℤ) ≤ room.lower j - B.lower j ∧
      (outerMargin : ℤ) ≤ B.upper j - room.upper j := by
    have h := G.wall j
    change _ ≤ room.lower j ∧ room.upper j + _ ≤ _ at h
    omega
  have hMR (p : V) : room.SeparatedBy (lanes p).footprint (guard : ℤ) := by
    obtain ⟨q, hq, he⟩ := hObsLane p
    simpa only [room, he] using G.originalAvoid q hq
  have hMO (p : ι) (hp : p ∈ I) : room.SeparatedBy (old p) (guard : ℤ) := by
    obtain ⟨q, hq, he⟩ := hObsOld p hp
    simpa only [room, he] using G.originalAvoid q hq
  have hRawNest (p : V ⊕ Unit) : (raw p).IsNestedIn B := by
    cases p with
    | inl p => exact hLaneNest p
    | inr p => exact G.nested
  have hRawSize (p : V ⊕ Unit) (j : Fin 3) : (minimum : ℤ) ≤ (raw p).upper j - (raw p).lower j := by
    cases p with
    | inl p => exact hLaneSize p j
    | inr p => exact (hMSize j).1
  have hRawWall (p : V ⊕ Unit) (j : Fin 3) :
      ((raw p).lower j = B.lower j ∨ (minimum : ℤ) ≤ (raw p).lower j - B.lower j) ∧
      ((raw p).upper j = B.upper j ∨ (minimum : ℤ) ≤ B.upper j - (raw p).upper j) := by
    cases p with
    | inl p => exact hLaneWall p j
    | inr p => exact ⟨Or.inr (hWallGap.trans (hActualWall j).1), Or.inr (hWallGap.trans (hActualWall j).2)⟩
  have hRawAxes (p : V ⊕ Unit) : ∃ own helper : Fin 3, helper ≠ own ∧
      (∀ j ≠ own, (raw p).upper j - (raw p).lower j ≤ (bound : ℤ)) ∧
      ((raw p).lower helper = B.lower helper ∨ 4 * (mesh : ℤ) ≤ (raw p).lower helper - B.lower helper) ∧
      ((raw p).upper helper = B.upper helper ∨ 4 * (mesh : ℤ) ≤ B.upper helper - (raw p).upper helper) := by
    cases p with
    | inl p =>
      obtain ⟨helper, hn, hlo, hhi⟩ := hLaneHelp p
      exact ⟨(lanes p).normal, helper, hn, hLaneShort p, hlo, hhi⟩
    | inr p =>
      have hM : 4 * (mesh : ℤ) ≤ outerMargin := by exact_mod_cast hMargin
      exact ⟨0, 1, by decide, fun j _ => (hMSize j).2,
        Or.inr (hM.trans (hActualWall 1).1), Or.inr (hM.trans (hActualWall 1).2)⟩
  have hRawPair : Pairwise fun p q => (raw p).SeparatedBy (raw q) (2 * (grow : ℤ) + 1) := by
    have hg : 2 * (grow : ℤ) + 1 ≤ guard := by exact_mod_cast hGuardPair
    rintro (p | p) (q | q) hn
    · exact hPair (fun h => hn (congrArg Sum.inl h))
    · obtain ⟨j, hj⟩ := (hMR p).lower_gap hg
      exact ⟨j, hj.symm⟩
    · exact (hMR q).lower_gap hg
    · exact (hn (congrArg Sum.inr (Subsingleton.elim _ _))).elim
  have hRawCharge (p : V ⊕ Unit) : finiteRegionCharge Q (raw p).finsetCells = 0 := by
    cases p with
    | inl p => exact (lanes p).footprint_charge_zero hP hM
    | inr p =>
      exact (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hSides room
        (fun j => (G.nested j).2.1) 0 (G.machinePeriodic 0)
  have hOldRaw (p : ι) (hp : p ∈ I) (q : V ⊕ Unit) :
      (old p).SeparatedBy (raw q) (4 * (mesh : ℤ) + (grow : ℤ) + 1) := by
    cases q with
    | inl q => exact hOldLane p hp q
    | inr q =>
      have hg : 4 * (mesh : ℤ) + (grow : ℤ) + 1 ≤ guard := by exact_mod_cast hGuardOld
      obtain ⟨j, hj⟩ := (hMO p hp).lower_gap hg
      exact ⟨j, hj.symm⟩
  have hRawCount : Fintype.card (V ⊕ Unit) ≤ laneCount + 1 := by simpa using hCount
  have hRead : (Finset.univ.biUnion fun p => (raw p).finsetCells) = parked ∪ room.finsetCells := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, parked]
    constructor
    · rintro ⟨p | p, hp⟩
      · exact Or.inl ⟨p, hp⟩
      · exact Or.inr hp
    · rintro (⟨p, hp⟩ | hp)
      · exact ⟨.inl p, hp⟩
      · exact ⟨.inr (), hp⟩
  have hDone := fill B raw I old phase mesh reach bound hRawCount hOldCount hMesh hMP hReach
    hF hCapacity hWalls hWide hRawNest hRawSize hRawWall hRawAxes hRoom hRawPair hRawCharge hOldNest
    hOldSize hOldWall hOldPair hOldRaw hZero
  constructor
  · intro u hu
    apply Finset.mem_sdiff.mpr
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      exact ⟨(hOldNest p hp).finsetCells_subset hu,
        fun hv => Finset.disjoint_left.mp ((hMO p hp).disjoint_finsetCells (Int.natCast_nonneg _)) hv hu⟩
    · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact ⟨(hLaneNest p).finsetCells_subset hu,
        fun hv => Finset.disjoint_left.mp ((hMR p).disjoint_finsetCells (Int.natCast_nonneg _)) hv hu⟩
  · rw [hRead, ← Finset.union_assoc] at hDone
    exact hDone



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_wallPhaseMachineExterior_four_periodBound_p2mProof_216b41d5cc71 := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_wallPhaseMachineExterior_four_periodBound_p2mProof_216b41d5cc71
