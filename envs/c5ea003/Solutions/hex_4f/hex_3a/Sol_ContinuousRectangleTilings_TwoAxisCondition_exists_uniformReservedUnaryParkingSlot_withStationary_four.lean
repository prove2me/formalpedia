-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniformReservedUnaryParkingSlot_withStationary_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:24:42.388242+00:00
-- url     : https://prove2.me/submissions/bad498a7-7da9-42df-b537-3baaa9a45770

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_22.hex_91.Def_RectangleTilingsConstructedUnaryParkingSlot
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Theorems.hex_7c.hex_4c.Thm_ContinuousRectangleTilings_exists_phaseTransportWindow
import Theorems.hex_30.hex_7e.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_constructedPositiveSingleMove_withReservedContinuingCutoff_four

/-! Read the exact normal intervals of movie clips into the phase processor. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings



namespace PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}













theorem normalLength_dvd (C : PeriodicMovieClip M movie) : (M : ℕ) ∣ C.normalLength := by
  apply Int.natCast_dvd_natCast.mp
  rw [C.normalLength_cast]
  exact C.periodic





end PeriodicMovieClip
end ContinuousRectangleTilings

end

/-! Bounded enlargement preserves contact sets and leaves specified
gaps between foreign carriers and native arenas. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.expanded_preserves_walls {d : ℕ}
    {A B E : HalfOpenLatticeBox d} {budget margin : ℤ}
    (hm : 0 ≤ margin) (hBA : B.IsNestedIn A) (hBE : B.IsNestedIn E) (hEA : E.IsNestedIn A)
    (hGrow : ∀ j, B.lower j - E.lower j < budget ∧ E.upper j - B.upper j < budget)
    (hWall : ∀ j, (B.lower j = A.lower j ∨ margin + budget ≤ B.lower j - A.lower j) ∧
      (B.upper j = A.upper j ∨ margin + budget ≤ A.upper j - B.upper j)) :
    ∀ j, ((E.lower j = A.lower j ↔ B.lower j = A.lower j) ∧
        (E.upper j = A.upper j ↔ B.upper j = A.upper j)) ∧
      (E.lower j = A.lower j ∨ margin < E.lower j - A.lower j) ∧
      (E.upper j = A.upper j ∨ margin < A.upper j - E.upper j) := by
  intro j
  have hInner := hBE j
  have hOuter := hEA j
  have hg := hGrow j
  obtain ⟨hLo, hHi⟩ := hWall j
  have hLower : (E.lower j = A.lower j ↔ B.lower j = A.lower j) ∧
      (E.lower j = A.lower j ∨ margin < E.lower j - A.lower j) := by
    rcases hLo with h | h
    · have he : E.lower j = A.lower j := by omega
      exact ⟨by simp only [he, h], Or.inl he⟩
    · have he : margin < E.lower j - A.lower j := by omega
      have hne : E.lower j ≠ A.lower j := by omega
      have hne' : B.lower j ≠ A.lower j := by omega
      exact ⟨by simp only [hne, hne'], Or.inr he⟩
  have hUpper : (E.upper j = A.upper j ↔ B.upper j = A.upper j) ∧
      (E.upper j = A.upper j ∨ margin < A.upper j - E.upper j) := by
    rcases hHi with h | h
    · have he : E.upper j = A.upper j := by omega
      exact ⟨by simp only [he, h], Or.inl he⟩
    · have he : margin < A.upper j - E.upper j := by omega
      have hne : E.upper j ≠ A.upper j := by omega
      have hne' : B.upper j ≠ A.upper j := by omega
      exact ⟨by simp only [hne, hne'], Or.inr he⟩
  exact ⟨⟨hLower.1, hUpper.1⟩, hLower.2, hUpper.2⟩





end ContinuousRectangleTilings

/-! Assign exact absolute normal phases to the collector's scheduled slots. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}





theorem phaseResidue_readback (X : PeriodicMovieClip M movie) :
    ((X.phaseResidue.val : ℕ) : ℤ) = X.normalStart % (M : ℤ) := by
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')

theorem phaseGroup_eq_iff (X : PeriodicMovieClip M movie) (r : CollectorPhaseGroup M) :
    X.phaseGroup = r ↔ X.axis = movie.succAbove r.1 ∧ X.normalStart ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] := by
  have hrLo : (0 : ℤ) ≤ r.2.val := Int.natCast_nonneg _
  have hrHi : (r.2.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr r.2.isLt
  have hMod : (r.2.val : ℤ) % (M : ℤ) = (r.2.val : ℤ) := Int.emod_eq_of_lt hrLo hrHi
  constructor
  · intro h
    have ha : X.normal = r.1 := congrArg Prod.fst h
    have hp : X.phaseResidue = r.2 := congrArg Prod.snd h
    refine ⟨congrArg movie.succAbove ha, ?_⟩
    change X.normalStart % (M : ℤ) = (r.2.val : ℤ) % (M : ℤ)
    rw [hMod, ← X.phaseResidue_readback, hp]
  · rintro ⟨ha, hp⟩
    apply Prod.ext
    · exact Fin.succAbove_right_injective ha
    · apply Fin.ext
      apply Int.ofNat_inj.mp
      change ((X.phaseResidue.val : ℕ) : ℤ) = (r.2.val : ℤ)
      rw [X.phaseResidue_readback]
      rw [← hMod]
      exact hp



end ContinuousRectangleTilings.PeriodicMovieClip

end

/-! One simultaneous lane choice is reused by every chronological
batch. No previously parked lane is moved when a later batch is born. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







namespace FixedRunParking

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}









theorem normalSupport (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (p : ι) (hp : p ∈ I) :
    (R.parked p).normalStart = (source p).normalStart ∧
      (R.parked p).normalLength = (source p).normalLength :=
  ⟨(source p).translateFootprint_normalStart _ (R.normal_fixed p hp),
    (source p).translateFootprint_normalLength _⟩

theorem parked_width (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (p : ι) (j : Fin 3) :
    (R.parked p).footprint.upper j - (R.parked p).footprint.lower j =
      (source p).footprint.upper j - (source p).footprint.lower j := by
  change R.shift p j + (source p).footprint.upper j - (R.shift p j + (source p).footprint.lower j) = _
  ring





end FixedRunParking
end ContinuousRectangleTilings

end

/-! Keep the actual normal endpoint buffers along a run and its recodings. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings



theorem PeriodicMovieClip.normalWallMargins_congr {M : ℕ+} {movie : Fin 4}
    {C D : PeriodicMovieClip M movie} (A : HalfOpenLatticeBox 4) (floor : ℕ)
    (hAxis : C.axis = D.axis) (hStart : C.normalStart = D.normalStart)
    (hLength : C.normalLength = D.normalLength) :
    C.NormalWallMargins A floor ↔ D.NormalWallMargins A floor := by
  simp only [PeriodicMovieClip.NormalWallMargins, hAxis, hStart, hLength]







end ContinuousRectangleTilings

end

/-! Enumerate the actual sources for unary parking. Throughout the
sequence every stationary footprint is either the unchanged original
or its one prescribed translation. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open scoped Classical

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
  {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
  {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}













theorem unary_state_guards (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    {localGap : ℤ} (hGap : localGap ≤ (gap : ℤ))
    (hStart : (I : Set ι).Pairwise fun p q => (source p).footprint.SeparatedBy (source q).footprint localGap)
    (hPhysical : ∀ p ∈ I, ∀ q ∈ J, (source p).footprint.SeparatedBy (obstacle q) localGap) (k : ℕ) :
    ((I : Set ι).Pairwise fun p q =>
      (R.state (unaryOrder I) k p).footprint.SeparatedBy (R.state (unaryOrder I) k q).footprint localGap) ∧
    (∀ p ∈ I, ∀ q ∈ J, (R.state (unaryOrder I) k p).footprint.SeparatedBy (obstacle q) localGap) := by
  have narrow {A B : HalfOpenLatticeBox 3} (h : A.SeparatedBy B (gap : ℤ)) : A.SeparatedBy B localGap := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩
  constructor
  · intro p hp q hq hne
    by_cases a : unaryOrder I p < k <;> by_cases b : unaryOrder I q < k
    · simpa only [state, if_pos a, if_pos b] using narrow (R.separated hp hq hne)
    · simpa only [state, if_pos a, if_neg b] using narrow (R.clears_sources p hp q hq)
    · obtain ⟨j, hj⟩ := narrow (R.clears_sources q hq p hp)
      simpa only [state, if_neg a, if_pos b] using
        (show (source p).footprint.SeparatedBy (R.parked q).footprint localGap from ⟨j, hj.symm⟩)
    · simpa only [state, if_neg a, if_neg b] using hStart hp hq hne
  · intro p hp q hq
    by_cases h : unaryOrder I p < k
    · simpa only [state, if_pos h] using narrow (R.clears_obstacles p hp q hq)
    · simpa only [state, if_neg h] using hPhysical p hp q hq

theorem unary_destination_guard (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (k : ℕ) {p q : ι} (hp : p ∈ I) (hq : q ∈ I) (hne : p ≠ q) :
    (R.parked p).footprint.SeparatedBy (R.state (unaryOrder I) k q).footprint (gap : ℤ) := by
  by_cases h : unaryOrder I q < k
  · simpa only [state, if_pos h] using R.separated hp hq hne
  · simpa only [state, if_neg h] using R.clears_sources p hp q hq

theorem unary_state_normalSupport (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (k : ℕ) (p : ι) (hp : p ∈ I) :
    (R.state (unaryOrder I) k p).normal = (source p).normal ∧
    (R.state (unaryOrder I) k p).normalStart = (source p).normalStart ∧
    (R.state (unaryOrder I) k p).normalLength = (source p).normalLength := by
  by_cases h : unaryOrder I p < k
  · simpa only [state, if_pos h] using
      (show (R.parked p).normal = (source p).normal ∧ _ from ⟨rfl, R.normalSupport p hp⟩)
  · simp only [state, if_neg h, and_self]

end ContinuousRectangleTilings.FixedRunParking

end

/-! Select the literal normal window for a collector slot. A terminal that
retains its original endpoint margins lies in the central slab, including
when it meets an outer wall in its own normal direction. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



namespace SelectedLiteralPhaseWindow

variable {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}





theorem exists_of_room (A : HalfOpenLatticeBox 3) (r : CollectorPhaseGroup M) (pad : ℕ)
    (hRoom : 2 * ((pad : ℤ) + (M : ℤ)) < A.upper r.1 - A.lower r.1) :
    Nonempty (SelectedLiteralPhaseWindow A r pad) := by
  obtain ⟨lo, hi, n, hlo, hhi, hn, hLen, hStart, hFinish, hAtL, hAtU, hL, hU, fit⟩ :=
    exists_phaseTransportWindow M pad (r.2.val : ℤ) (A.lower r.1) (A.upper r.1) hRoom
  subst hi
  refine ⟨⟨lo, n, hlo, hhi, hn, hStart, hFinish, hAtL, hAtU, ?_, ?_, ?_⟩⟩
  · simpa only [Nat.cast_add] using hL
  · simpa only [Nat.cast_add] using hU
  · intro m t h X hGroup hWall
    have hSide := (X.phaseGroup_eq_iff r).mp hGroup
    have hAxis : X.normal = r.1 := Fin.succAbove_right_injective hSide.1
    have hStop : X.normalStart + (X.normalLength : ℤ) ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] := by
      have hD : (M : ℤ) ∣ (X.normalLength : ℤ) := Int.natCast_dvd_natCast.mpr X.normalLength_dvd
      simpa only [add_zero] using hSide.2.add (Int.modEq_zero_iff_dvd.mpr hD)
    unfold PeriodicMovieClip.NormalWallMargins at hWall
    simp only [PeriodicMovieClip.axis, extrudedBox_transverse_lower, extrudedBox_transverse_upper, hAxis,
      Nat.cast_add] at hWall
    exact fit X.normalStart (X.normalStart + (X.normalLength : ℤ)) hSide.2 hStop hWall.1 hWall.2





end SelectedLiteralPhaseWindow
end ContinuousRectangleTilings

end

/-! The fixed-depth phase caps do not swallow any stationary rod.
The original positive wall gap pays for alignment inside the central
window even when a different rod is attached to an outer wall. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.SelectedLiteralPhaseWindow

variable {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}

theorem stationary_alignment_ready (window : SelectedLiteralPhaseWindow A r pad)
    (B : HalfOpenLatticeBox 3) (reach : ℕ) (hNest : B.IsNestedIn A)
    (hWidth : ((pad + (M : ℕ) : ℕ) : ℤ) ≤ B.upper r.1 - B.lower r.1)
    (hWalls :
      (B.lower r.1 = A.lower r.1 ∨ ((pad + (M : ℕ) + reach : ℕ) : ℤ) ≤ B.lower r.1 - A.lower r.1) ∧
      (B.upper r.1 = A.upper r.1 ∨ ((pad + (M : ℕ) + reach : ℕ) : ℤ) ≤ A.upper r.1 - B.upper r.1)) :
    (B.lower r.1 < window.finish ∧ window.start < B.upper r.1) ∧
      (B.lower r.1 ≤ window.start ∨ (reach : ℤ) ≤ B.lower r.1 - window.start) ∧
      (window.finish ≤ B.upper r.1 ∨ (reach : ℤ) ≤ window.finish - B.upper r.1) := by
  have hLow := window.lowerDepth
  have hHigh : A.upper r.1 - window.finish < ((pad + (M : ℕ) : ℕ) : ℤ) := window.upperDepth
  have hStart := window.startInside
  have hFinish : window.finish ≤ A.upper r.1 := window.finishInside
  have hIn := hNest r.1
  push_cast at hWalls hWidth hLow hHigh
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
  · rcases hWalls.1 with he | h
    · exact Or.inl (he ▸ hStart)
    · exact Or.inr (by omega)
  · rcases hWalls.2 with he | h
    · exact Or.inl (he ▸ hFinish)
    · exact Or.inr (by omega)

end ContinuousRectangleTilings.SelectedLiteralPhaseWindow

end

/-! Uniform stationary-lane estimates throughout the literal parking
order. Only transverse positions change. The early normal wall gaps
therefore apply at every later move without enlarging the source. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open scoped Classical

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
  {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
  {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}

theorem unary_state_width (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (k : ℕ) (p : ι) (j : Fin 3) :
    (R.state (unaryOrder I) k p).footprint.upper j - (R.state (unaryOrder I) k p).footprint.lower j =
      (source p).footprint.upper j - (source p).footprint.lower j := by
  by_cases h : unaryOrder I p < k
  · simpa only [state, if_pos h] using R.parked_width p j
  · simp only [state, if_neg h]

theorem unary_state_literal_geometry (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (k : ℕ) (p : ι) (hp : p ∈ I) (early : ℕ) (hLate : early ≤ margin)
    (hNest : (source p).footprint.IsNestedIn ambient)
    (hTransverse : ∀ j ≠ (source p).normal,
      ambient.lower j + (early : ℤ) ≤ (source p).footprint.lower j ∧
      (source p).footprint.upper j + (early : ℤ) ≤ ambient.upper j) :
    let B := (R.state (unaryOrder I) k p).footprint
    let own := (source p).normal
    B.IsNestedIn ambient ∧
    B.lower own = (source p).footprint.lower own ∧ B.upper own = (source p).footprint.upper own ∧
    (M : ℤ) ∣ B.upper own - B.lower own ∧
    ∀ j ≠ own, ambient.lower j + (early : ℤ) ≤ B.lower j ∧ B.upper j + (early : ℤ) ≤ ambient.upper j := by
  intro B own
  by_cases h : unaryOrder I p < k
  · have hLow : B.lower own = (source p).footprint.lower own := by
      simp only [B, state, if_pos h, parked]
      change R.shift p (source p).normal + (source p).footprint.lower own = (source p).footprint.lower own
      rw [R.normal_fixed p hp, zero_add]
    have hUp : B.upper own = (source p).footprint.upper own := by
      simp only [B, state, if_pos h, parked]
      change R.shift p (source p).normal + (source p).footprint.upper own = (source p).footprint.upper own
      rw [R.normal_fixed p hp, zero_add]
    refine ⟨?_, hLow, hUp, ?_, ?_⟩
    · simpa only [B, state, if_pos h, parked] using R.nested p hp
    · rw [hLow, hUp]
      exact (source p).periodic
    · intro j hj
      have hw := R.transverse_margin p hp j hj
      change ambient.lower j + (margin : ℤ) ≤ (R.parked p).footprint.lower j ∧
        (R.parked p).footprint.upper j + (margin : ℤ) ≤ ambient.upper j at hw
      have hEarly := Int.ofNat_le.mpr hLate
      simp only [B, state, if_pos h]
      exact ⟨by omega, by omega⟩
  · simp only [B, state, if_neg h]
    exact ⟨hNest, trivial, trivial, (source p).periodic, hTransverse⟩



end ContinuousRectangleTilings.FixedRunParking

end

/-! A box that covers or avoids a literal phase cap has an exact cap
readback using its own lateral enclosure. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem phaseCap_slab_cover_or_avoid {A R : HalfOpenLatticeBox 3} (axis : Fin 3)
    (lo hi : ℤ)
    (hLower : lo ≤ R.lower axis ∨ R.lower axis = A.lower axis ∧ lo ≤ R.upper axis)
    (hUpper : R.upper axis ≤ hi ∨ R.upper axis = A.upper axis ∧ R.lower axis ≤ hi) :
    ((R.upper axis ≤ A.lower axis ∨ lo ≤ R.lower axis) ∨
      R.lower axis ≤ A.lower axis ∧ lo ≤ R.upper axis) ∧
    ((R.upper axis ≤ hi ∨ A.upper axis ≤ R.lower axis) ∨
      R.lower axis ≤ hi ∧ A.upper axis ≤ R.upper axis) := by
  exact ⟨hLower.imp Or.inr (fun h => ⟨h.1.le, h.2⟩),
    hUpper.imp Or.inl (fun h => ⟨h.2, h.1.ge⟩)⟩

theorem SelectedLiteralPhaseWindow.rounded_cover_or_avoid {M : ℕ+} {A : HalfOpenLatticeBox 3}
    {r : CollectorPhaseGroup M} {pad : ℕ}
    (W : SelectedLiteralPhaseWindow A r pad) (raw E : HalfOpenLatticeBox 3)
    (own : Fin 3) (growth clearance : ℕ)
    (hClear : pad + (M : ℕ) + growth ≤ clearance) (hRaw : raw.IsNestedIn E) (hE : E.IsNestedIn A)
    (hWidth : ((pad + (M : ℕ) : ℕ) : ℤ) ≤ raw.upper r.1 - raw.lower r.1)
    (hGrow : raw.lower r.1 - E.lower r.1 < (growth : ℤ) ∧ E.upper r.1 - raw.upper r.1 < (growth : ℤ))
    (hMargins : ∀ j ≠ own,
      A.lower j + (clearance : ℤ) ≤ raw.lower j ∧ raw.upper j + (clearance : ℤ) ≤ A.upper j)
    (hBefore : raw.lower own = A.lower own ∨ (clearance : ℤ) ≤ raw.lower own - A.lower own)
    (hAfter : raw.upper own = A.upper own ∨ (clearance : ℤ) ≤ A.upper own - raw.upper own) :
    ((E.upper r.1 ≤ A.lower r.1 ∨ W.start ≤ E.lower r.1) ∨
      E.lower r.1 ≤ A.lower r.1 ∧ W.start ≤ E.upper r.1) ∧
    ((E.upper r.1 ≤ W.finish ∨ A.upper r.1 ≤ E.lower r.1) ∨
      E.lower r.1 ≤ W.finish ∧ A.upper r.1 ≤ E.upper r.1) := by
  have hSize : ((pad + (M : ℕ) + growth : ℕ) : ℤ) ≤ (clearance : ℤ) := Int.ofNat_le.mpr hClear
  have hL := W.lowerDepth
  have hU := W.upperDepth
  change A.upper r.1 - W.finish < ((pad + (M : ℕ) : ℕ) : ℤ) at hU
  have hl := (hRaw r.1).1
  have hu := (hRaw r.1).2.2
  have hlE := (hE r.1).1
  have huE := (hE r.1).2.2
  push_cast at hSize hL hU hWidth
  apply phaseCap_slab_cover_or_avoid r.1 W.start W.finish
  · by_cases he : r.1 = own
    · subst own
      rcases hBefore with hh | hh
      · right
        exact ⟨by omega, by omega⟩
      · exact Or.inl (by omega)
    · have hm := (hMargins r.1 he).1
      exact Or.inl (by omega)
  · by_cases he : r.1 = own
    · subst own
      rcases hAfter with hh | hh
      · right
        exact ⟨by omega, by omega⟩
      · exact Or.inl (by omega)
    · have hm := (hMargins r.1 he).2
      exact Or.inl (by omega)

end ContinuousRectangleTilings

end

/-! Apply the constructed positive move to the actual unary parking
slot. All old lanes are the literal original-or-parked registry. The
required source guards are fixed before any source count or chronology.
Only native W geometry and its exact projected complement fill remain
external; the continuing enlargement and physical disjointness do not.
-/

set_option autoImplicit false
set_option maxHeartbeats 15000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}





end FixedRunParking.UnaryParkingConnectors



theorem unarySlotSourceClearance_bounds (M : ℕ+) (C gridMesh pad : ℕ) (depth : Fin 3 → ℕ) :
    let clearance := unarySlotSourceClearance M C gridMesh pad depth
    0 < clearance ∧ C + 3 * gridMesh ≤ clearance ∧
      pad + (M : ℕ) + (C + (M : ℕ)) ≤ clearance ∧
      pad + (M : ℕ) + (C + 2 * gridMesh) ≤ clearance ∧ ∀ j, depth j ≤ clearance := by
  intro clearance
  have hWall : C + 3 * gridMesh ≤ clearance := (Nat.le_max_left _ _).trans (Nat.le_succ _)
  have hLarge : pad + (M : ℕ) + max (C + (M : ℕ)) (C + 2 * gridMesh) ≤ clearance :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_succ _))
  have hReach := Nat.le_max_left (C + (M : ℕ)) (C + 2 * gridMesh)
  have hGrowth := Nat.le_max_right (C + (M : ℕ)) (C + 2 * gridMesh)
  refine ⟨by dsimp only [clearance, unarySlotSourceClearance]; omega, hWall, by omega, by omega, ?_⟩
  intro j
  exact (Finset.le_sup (Finset.mem_univ j)).trans
    ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_succ _)))



end ContinuousRectangleTilings

end

/-! Literal cap cuts and transverse wall guards for the selected rods. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem SelectedLiteralPhaseWindow.paddedContinuingCaps_of_wallClearance
    {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}
    (W : SelectedLiteralPhaseWindow A r pad) (raw E : HalfOpenLatticeBox 3)
    (own : Fin 3) (growth rim clearance : ℕ)
    (hRaw : raw.IsNestedIn A) (hInner : raw.IsNestedIn E) (hOuter : E.IsNestedIn A)
    (hDepth : pad + (M : ℕ) + growth ≤ clearance) (hRim : rim + growth ≤ clearance)
    (hWidth : ((pad + (M : ℕ) : ℕ) : ℤ) ≤ raw.upper r.1 - raw.lower r.1)
    (hGrow : ∀ j, raw.lower j - E.lower j < (growth : ℤ) ∧ E.upper j - raw.upper j < (growth : ℤ))
    (hTrans : ∀ j ≠ own, A.lower j + (clearance : ℤ) ≤ raw.lower j ∧
      raw.upper j + (clearance : ℤ) ≤ A.upper j)
    (hBefore : raw.lower own = A.lower own ∨ (clearance : ℤ) ≤ raw.lower own - A.lower own)
    (hAfter : raw.upper own = A.upper own ∨ (clearance : ℤ) ≤ A.upper own - raw.upper own) :
    (∀ j, (E.lower j = A.lower j ∨ (rim : ℤ) ≤ E.lower j - A.lower j) ∧
      (E.upper j = A.upper j ∨ (rim : ℤ) ≤ A.upper j - E.upper j)) ∧
    (∀ j ≠ own, A.lower j + (rim : ℤ) ≤ E.lower j ∧ E.upper j + (rim : ℤ) ≤ A.upper j) ∧
    (((E.upper r.1 ≤ A.lower r.1 ∨ W.start ≤ E.lower r.1) ∨
      E.lower r.1 ≤ A.lower r.1 ∧ W.start ≤ E.upper r.1) ∧
    ((E.upper r.1 ≤ W.finish ∨ A.upper r.1 ≤ E.lower r.1) ∨
      E.lower r.1 ≤ W.finish ∧ A.upper r.1 ≤ E.upper r.1)) := by
  have hR : (rim : ℤ) + (growth : ℤ) ≤ clearance := by exact_mod_cast hRim
  have hWall (j : Fin 3) : (raw.lower j = A.lower j ∨ (rim : ℤ) + (growth : ℤ) ≤ raw.lower j - A.lower j) ∧
      (raw.upper j = A.upper j ∨ (rim : ℤ) + (growth : ℤ) ≤ A.upper j - raw.upper j) := by
    by_cases hj : j = own
    · subst j
      exact ⟨hBefore.imp id (hR.trans ·), hAfter.imp id (hR.trans ·)⟩
    · obtain ⟨hl, hu⟩ := hTrans j hj
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  refine ⟨?_, ?_, W.rounded_cover_or_avoid raw E own growth clearance hDepth hInner hOuter hWidth
    (hGrow r.1) hTrans hBefore hAfter⟩
  · intro j
    have h := HalfOpenLatticeBox.expanded_preserves_walls (Int.natCast_nonneg rim) hRaw hInner hOuter hGrow hWall j
    exact ⟨h.2.1.imp id LT.lt.le, h.2.2.imp id LT.lt.le⟩
  · intro j hj
    have h := hTrans j hj
    have hg := hGrow j
    omega

end ContinuousRectangleTilings

/-! A parked line from an earlier event can remain at its actual location
while a later source is moved. Its normal endpoints and its helper axis
give the same stationary estimates as a waiting source in that move. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings



theorem continuingHelperAxis_ne (own target : Fin 3) :
    continuingHelperAxis own target ≠ own ∧ continuingHelperAxis own target ≠ target := by
  fin_cases own <;> fin_cases target <;> decide



namespace StationaryUnaryRod

variable {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
  {X : PeriodicMovieClip M movie} {minimum rawBound clearance : ℕ}
  (L : StationaryUnaryRod A X minimum rawBound clearance)

include L

theorem walls (j : Fin 3) :
    (X.footprint.lower j = A.lower j ∨ (clearance : ℤ) ≤ X.footprint.lower j - A.lower j) ∧
    (X.footprint.upper j = A.upper j ∨ (clearance : ℤ) ≤ A.upper j - X.footprint.upper j) := by
  by_cases hj : j = X.normal
  · subst j
    exact L.normal
  · obtain ⟨hl, hu⟩ := L.transverse j hj
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

theorem helper (target : Fin 3) (hClearance : 0 < clearance) :
    let j := continuingHelperAxis X.normal target
    j ≠ X.normal ∧ j ≠ target ∧ A.lower j < X.footprint.lower j ∧ X.footprint.upper j < A.upper j := by
  dsimp only
  obtain ⟨hn, ht⟩ := continuingHelperAxis_ne X.normal target
  obtain ⟨hl, hu⟩ := L.transverse _ hn
  have hp : 0 < (clearance : ℤ) := Int.ofNat_lt.mpr hClearance
  exact ⟨hn, ht, by omega, by omega⟩

theorem nonspanning (hClearance : 0 < clearance) (j : Fin 3) :
    A.lower j < X.footprint.lower j ∨ X.footprint.upper j < A.upper j := by
  by_cases hj : j = X.normal
  · rw [hj]
    exact L.nonspan
  · have hp : 0 < (clearance : ℤ) := Int.ofNat_lt.mpr hClearance
    exact Or.inl (lt_of_lt_of_le (by omega) (L.transverse j hj).1)

theorem alignment {r : CollectorPhaseGroup M} {pad : ℕ} (W : SelectedLiteralPhaseWindow A r pad)
    (reach : ℕ) (hEarly : pad + (M : ℕ) + reach ≤ clearance)
    (hMin : 0 < minimum)
    (hContact : X.footprint.lower r.1 = A.lower r.1 ∨ X.footprint.upper r.1 = A.upper r.1 →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ X.footprint.upper r.1 - X.footprint.lower r.1) :
    (X.footprint.lower r.1 < W.finish ∧ W.start < X.footprint.upper r.1) ∧
    (X.footprint.lower r.1 ≤ W.start ∨ (reach : ℤ) ≤ X.footprint.lower r.1 - W.start) ∧
    (W.finish ≤ X.footprint.upper r.1 ∨ (reach : ℤ) ≤ W.finish - X.footprint.upper r.1) := by
  obtain ⟨hl, hu⟩ := L.walls r.1
  by_cases ht : X.footprint.lower r.1 = A.lower r.1 ∨ X.footprint.upper r.1 = A.upper r.1
  · have hc := Int.ofNat_le.mpr hEarly
    exact W.stationary_alignment_ready X.footprint reach L.nested (hContact ht)
      ⟨hl.imp id hc.trans, hu.imp id hc.trans⟩
  · push_neg at ht
    have hL := hl.resolve_left ht.1
    have hU := hu.resolve_left ht.2
    have hDepthLo := W.lowerDepth
    have hDepthHi : A.upper r.1 - W.finish < ((pad + (M : ℕ) : ℕ) : ℤ) := W.upperDepth
    have hWide := (Int.ofNat_lt.mpr hMin).trans_le (L.minWidth r.1)
    have hClear := Int.ofNat_le.mpr hEarly
    push_cast at hClear hDepthLo hDepthHi
    exact ⟨⟨by omega, by omega⟩, Or.inr (by omega), Or.inr (by omega)⟩

theorem paddedCaps {r : CollectorPhaseGroup M} {pad : ℕ} (W : SelectedLiteralPhaseWindow A r pad)
    (E : HalfOpenLatticeBox 3) (growth rim : ℕ)
    (hInner : X.footprint.IsNestedIn E) (hOuter : E.IsNestedIn A)
    (hDepth : pad + (M : ℕ) + growth ≤ clearance) (hRim : rim + growth ≤ clearance)
    (hContact : X.footprint.lower r.1 = A.lower r.1 ∨ X.footprint.upper r.1 = A.upper r.1 →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ X.footprint.upper r.1 - X.footprint.lower r.1)
    (hGrow : ∀ j, X.footprint.lower j - E.lower j < (growth : ℤ) ∧
      E.upper j - X.footprint.upper j < (growth : ℤ)) :
    (∀ j, (E.lower j = A.lower j ∨ (rim : ℤ) ≤ E.lower j - A.lower j) ∧
      (E.upper j = A.upper j ∨ (rim : ℤ) ≤ A.upper j - E.upper j)) ∧
    (∀ j ≠ X.normal, A.lower j + (rim : ℤ) ≤ E.lower j ∧ E.upper j + (rim : ℤ) ≤ A.upper j) ∧
    (((E.upper r.1 ≤ A.lower r.1 ∨ W.start ≤ E.lower r.1) ∨
      E.lower r.1 ≤ A.lower r.1 ∧ W.start ≤ E.upper r.1) ∧
    ((E.upper r.1 ≤ W.finish ∨ A.upper r.1 ≤ E.lower r.1) ∨
      E.lower r.1 ≤ W.finish ∧ A.upper r.1 ≤ E.upper r.1)) := by
  by_cases ht : X.footprint.lower r.1 = A.lower r.1 ∨ X.footprint.upper r.1 = A.upper r.1
  · exact W.paddedContinuingCaps_of_wallClearance X.footprint E X.normal growth rim clearance
      L.nested hInner hOuter hDepth hRim (hContact ht) hGrow L.transverse L.normal.1 L.normal.2
  · push_neg at ht
    have hR : (rim : ℤ) + (growth : ℤ) ≤ clearance := by exact_mod_cast hRim
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have h := L.walls j
      have hw := HalfOpenLatticeBox.expanded_preserves_walls (Int.natCast_nonneg rim)
        L.nested hInner hOuter hGrow (fun k => ⟨(L.walls k).1.imp id hR.trans, (L.walls k).2.imp id hR.trans⟩) j
      exact ⟨hw.2.1.imp id LT.lt.le, hw.2.2.imp id LT.lt.le⟩
    · intro j hj
      have h := L.transverse j hj
      have hg := hGrow j
      omega
    · have hw := L.walls r.1
      have hLo := hw.1.resolve_left ht.1
      have hHi := hw.2.resolve_left ht.2
      have hg := hGrow r.1
      have hd := Int.ofNat_le.mpr hDepth
      have hA := W.lowerDepth
      have hB : A.upper r.1 - W.finish < ((pad + (M : ℕ) : ℕ) : ℤ) := W.upperDepth
      push_cast at hd hA hB
      exact ⟨Or.inl (Or.inr (by omega)), Or.inl (Or.inl (by omega))⟩

end StationaryUnaryRod

namespace FixedRunParking

open scoped Classical

theorem stationaryUnaryRod_state {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin minimum bound clearance : ℕ}
    (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (k : ℕ) (p : ι) (hp : p ∈ I) (hLate : clearance ≤ margin)
    (h : StationaryUnaryRod ambient (source p) minimum bound clearance) :
    StationaryUnaryRod ambient (R.state (unaryOrder I) k p) minimum bound clearance := by
  have hNormal : (R.state (unaryOrder I) k p).normal = (source p).normal := by
    by_cases hk : unaryOrder I p < k
    · simp only [state, if_pos hk, parked, PeriodicMovieClip.translateFootprint]
    · simp only [state, if_neg hk]
  obtain ⟨hNest, hL, hU, _, hTrans⟩ :=
    R.unary_state_literal_geometry k p hp clearance hLate h.nested h.transverse
  refine ⟨hNest, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [R.unary_state_width]
    exact h.minWidth j
  · intro j hj
    rw [R.unary_state_width]
    exact h.maxWidth j (by simpa only [hNormal] using hj)
  · intro j hj
    exact hTrans j (by simpa only [hNormal] using hj)
  · rw [hNormal, hL, hU]
    exact h.normal
  · rw [hNormal, hL, hU]
    exact h.nonspan

end FixedRunParking
end ContinuousRectangleTilings

end

/-! Select the continuing rods before building the native wrapper. -/

set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_uniformReservedUnaryParkingSlot_withStationary_four_p2mProof_745708654c3f {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ minimum C : ℕ, 0 < minimum ∧ 0 < C ∧ C ≤ (M : ℕ) ∧
    ∀ bound rawBound minWidth pad : ℕ, minimum ≤ minWidth → minWidth + (M : ℕ) ≤ bound →
    ∃ moveGap depth mesh : Fin 3 → ℕ, ∃ gridMesh : ℕ,
    (∀ axis, 0 < mesh axis) ∧ 0 < gridMesh ∧ (M : ℕ) ∣ gridMesh ∧
    (∀ axis, mesh axis ≤ gridMesh ∧ twoWindowGridPhaseWidth M bound (depth axis) ≤ gridMesh) ∧
    let growth := C + 2 * gridMesh
    let rim := 3 * gridMesh + (1 + growth)
    let clearance := max (unarySlotSourceClearance M C gridMesh pad depth) (rim + growth)
    let separation := 1 + growth + growth
    ∀ {ι κ σ : Type} {ambient : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish arrival : ℤ}
      (R : FixedRunParking M movie ambient I source J obstacle gap margin)
      (chronology : LiteralMovieChronology start finish M) (hCount : chronology.count = I.card)
      (D : FixedRunParking.UnaryParkingConnectors (P := P) R chronology hCount arrival minWidth)
      (p : ↥I) (residue : Site 3)
      (active : Finset κ) (physical : Finset (Site 3))
      (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie) (registered : σ → κ),
    let slot := chronology.cell (FixedRunParking.unaryOrder I p.val)
    let axis := (source p.val).normal
    let moving := I.erase p.val
    let live := moving.disjSum fixed
    let clip := Sum.elim (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val)) fixedClip
    let own := fun q => (clip q).normal
    let rawRod := fun q => (clip q).footprint
    let raw := live.biUnion (fun q => (rawRod q).finsetCells)
    clearance ≤ margin → separation ≤ gap →
    (∀ j, ambient.lower j ≤ ambient.upper j) →
    (∀ q ∈ I, (source q).footprint.IsNestedIn ambient) →
    (∀ q ∈ I, ∀ j, (C : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = ambient.lower n ∨ (source q).footprint.upper n = ambient.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper n - (source q).footprint.lower n) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal,
      (minimum : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j ∧
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (bound : ℤ)) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal,
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (rawBound : ℤ)) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal,
      ambient.lower j + (clearance : ℤ) ≤ (source q).footprint.lower j ∧
      (source q).footprint.upper j + (clearance : ℤ) ≤ ambient.upper j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = ambient.lower n ∨ (clearance : ℤ) ≤ (source q).footprint.lower n - ambient.lower n) ∧
      ((source q).footprint.upper n = ambient.upper n ∨ (clearance : ℤ) ≤ ambient.upper n - (source q).footprint.upper n)) →
    (∀ q ∈ I, let n := (source q).normal
      ambient.lower n < (source q).footprint.lower n ∨ (source q).footprint.upper n < ambient.upper n) →
    (I : Set ι).Pairwise (fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    max C (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis)) ≤ slot.width →
    2 * ((pad : ℤ) + (M : ℤ)) < ambient.upper axis - ambient.lower axis →
    (∀ j ≠ axis, (gridMesh : ℤ) ≤ ambient.upper j - ambient.lower j) →
    active ⊆ J →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) (separation : ℤ)) →
    physical ⊆ active.biUnion (fun j => (obstacle j).finsetCells) →
    (∀ u ∈ fixed, StationaryUnaryRod ambient (fixedClip u) C rawBound clearance) →
    (∀ u ∈ fixed, let n := (fixedClip u).normal
      ((fixedClip u).footprint.lower n = ambient.lower n ∨ (fixedClip u).footprint.upper n = ambient.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip u).footprint.upper n - (fixedClip u).footprint.lower n) →
    (∀ u ∈ fixed, registered u ∈ J ∧ obstacle (registered u) = (fixedClip u).footprint) →
    ((fixed : Set σ).Pairwise fun u v => (fixedClip u).footprint.SeparatedBy (fixedClip v).footprint (separation : ℤ)) →
    (∀ u ∈ fixed, ∀ j ∈ active, (fixedClip u).footprint.SeparatedBy (obstacle j) (separation : ℤ)) →
    ∃ window : SelectedLiteralPhaseWindow ambient (source p.val).phaseGroup pad,
    ∃ planePhase : Site 2, ∃ basePhase : Site 3,
    (∀ j : Fin 2, basePhase (axis.succAbove (phaseLateralEquiv movie axis (phaseMovieFirstEquiv movie axis)
      (phaseMovieFirstEquiv_spec movie axis) j)) = planePhase j) ∧
    (∀ j ≠ axis, 0 ≤ basePhase j ∧ basePhase j < (gridMesh : ℤ) ∧ basePhase j ≡ residue j [ZMOD (M : ℤ)]) ∧
    (∀ b : Bool, ∀ j ≠ axis, ∀ cut,
      cut ∈ wallTrimmedGridCuts (ambient.lower j) (ambient.upper j) (basePhase j) gridMesh →
      cut ≤ (if b then (R.parked p.val).footprint else (source p.val).footprint).lower j - (depth axis : ℤ) ∨
      (if b then (R.parked p.val).footprint else (source p.val).footprint).upper j + (depth axis : ℤ) ≤ cut) ∧
    ∃ E : ι ⊕ σ → HalfOpenLatticeBox 3,
      (∀ q ∈ live, (rawRod q).IsNestedIn (E q) ∧ (E q).IsNestedIn ambient) ∧
      (∀ q ∈ live, ∀ j, (rawRod q).lower j - (E q).lower j < (growth : ℤ) ∧
        (E q).upper j - (rawRod q).upper j < (growth : ℤ)) ∧
      (∀ q ∈ live, ∀ j ≠ axis,
        (E q).lower j ∈ wallTrimmedGridCuts (ambient.lower j) (ambient.upper j) (basePhase j) gridMesh ∧
        (E q).upper j ∈ wallTrimmedGridCuts (ambient.lower j) (ambient.upper j) (basePhase j) gridMesh) ∧
      (∀ q ∈ live, ∀ j, ((E q).lower j = ambient.lower j ∨ (rim : ℤ) ≤ (E q).lower j - ambient.lower j) ∧
        ((E q).upper j = ambient.upper j ∨ (rim : ℤ) ≤ ambient.upper j - (E q).upper j)) ∧
      (∀ q ∈ live, ∀ j ≠ own q,
        (E q).upper j - (E q).lower j ≤ ((rawBound + growth + growth : ℕ) : ℤ) ∧
        ambient.lower j + (rim : ℤ) ≤ (E q).lower j ∧ (E q).upper j + (rim : ℤ) ≤ ambient.upper j) ∧
      (∀ q ∈ live,
        (((E q).upper axis ≤ ambient.lower axis ∨ window.start ≤ (E q).lower axis) ∨
          (E q).lower axis ≤ ambient.lower axis ∧ window.start ≤ (E q).upper axis) ∧
        (((E q).upper axis ≤ window.finish ∨ ambient.upper axis ≤ (E q).lower axis) ∨
          (E q).lower axis ≤ window.finish ∧ ambient.upper axis ≤ (E q).upper axis)) ∧
      (∀ q ∈ live, ∃ j ≠ axis, (M : ℤ) ∣ (E q).upper j - (E q).lower j) ∧
      ((live : Set (ι ⊕ σ)).Pairwise fun q u => (E q).SeparatedBy (E u) 1) ∧
      (∀ q ∈ live, (E q).SeparatedBy (source p.val).footprint 1 ∧ (E q).SeparatedBy (R.parked p.val).footprint 1) ∧
      Disjoint physical (live.biUnion fun q => (E q).finsetCells) ∧
      (∀ {ν : Type} (N : Finset ν) (W : ν → HalfOpenLatticeBox 3),
        FixedRunParking.UnaryParkingConnectors.NativeSlotGeometry D p window gridMesh growth basePhase physical N W →
        (∀ q ∈ fixed, ∀ v ∈ N, (fixedClip q).footprint.SeparatedBy (W v) ((1 + growth : ℕ) : ℤ)) →
        FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
          (((phaseCapCells ambient axis window.start window.finish ∪ N.biUnion (fun q => (W q).finsetCells)) \ physical) \
            live.biUnion (fun q => (E q).finsetCells)) →
        FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
          ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) := by
  obtain ⟨threshold, hThreshold, select⟩ := hP.exists_constructedPositiveSingleMove_withReservedContinuingCutoff_four movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hTM
  obtain ⟨minimum, C, hMinimum, hC, hCM, select⟩ := select M hM hTM
  refine ⟨minimum, C, hMinimum, hC, hCM, ?_⟩
  intro bound rawBound minWidth pad hMin hBound
  obtain ⟨moveGap, depth, mesh, gridMesh, hMesh, hGrid, hPeriodGrid, hGridBound, select⟩ := select bound rawBound
  refine ⟨moveGap, depth, mesh, gridMesh, hMesh, hGrid, hPeriodGrid, hGridBound, ?_⟩
  intro growth rim clearance separation ι κ σ ambient I source J obstacle gap margin start finish arrival R chronology hCount D p residue
    active physical fixed fixedClip registered slot axis moving live clip own rawRod raw
    hLate hGap hOrder hNest hSize hContactSource hSourceWidth hRawBound hTrans hNormal hNonspan
    hStart hSlot hWindowRoom hSpan hActive hObstacle hCovered hFixed hContactFixed hRegistered hFixedPair hFixedNative
  have hk : FixedRunParking.unaryOrder I p.val < chronology.count := hCount.symm ▸ FixedRunParking.unaryOrder_lt p.property
  have hSlotPeriod : (M : ℕ) ∣ slot.width := chronology.cell_width_dvd hk
  have hHeightC : C ≤ slot.width := (Nat.le_max_left _ _).trans hSlot
  have hHeightMesh : mesh axis ≤ slot.width := (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hSlot)
  have hBefore : minimum ≤ D.before p ∧ D.before p ≤ bound :=
    ⟨hMin.trans (D.widths p).1, (D.widths p).2.1.le.trans hBound⟩
  have hAfter : minimum ≤ D.after p ∧ D.after p ≤ bound :=
    ⟨hMin.trans (D.widths p).2.2.1, (D.widths p).2.2.2.1.le.trans hBound⟩
  have hTime : D.before p + D.after p + moveGap axis ≤ slot.width := by
    have hb := (D.widths p).2.1
    have ha := (D.widths p).2.2.2.1
    have hh := (Nat.le_max_right (mesh axis) _).trans ((Nat.le_max_right C _).trans hSlot)
    omega
  obtain ⟨hBasePos, hBaseWall, hBasePad, hBaseGrowth, hBaseDepth⟩ := unarySlotSourceClearance_bounds M C gridMesh pad depth
  have hBase : unarySlotSourceClearance M C gridMesh pad depth ≤ clearance := le_max_left _ _
  have hClear := hBasePos.trans_le hBase
  have hClearWall := hBaseWall.trans hBase
  have hClearPad := hBasePad.trans hBase
  have hClearGrowth := hBaseGrowth.trans hBase
  have hDepth (i : Fin 3) := (hBaseDepth i).trans hBase
  have hRimGrowth : rim + growth ≤ clearance := le_max_right _ _
  have hClearNormal : pad + (M : ℕ) ≤ clearance := by omega
  obtain ⟨window⟩ := SelectedLiteralPhaseWindow.exists_of_room ambient (source p.val).phaseGroup pad hWindowRoom
  have hMargin (j : Fin 3) (hj : j ≠ (source p.val).normal) :
      ambient.lower j + (depth axis : ℤ) ≤ (source p.val).footprint.lower j ∧
      (source p.val).footprint.upper j + (depth axis : ℤ) ≤ ambient.upper j := by
    have h := hTrans p.val p.property j hj
    have hd := Int.ofNat_le.mpr (hDepth axis)
    omega
  have hMoved (j : Fin 3) (hj : j ≠ (source p.val).normal) :
      ambient.lower j + (depth axis : ℤ) ≤ ((source p.val).footprint.translate (R.shift p.val)).lower j ∧
      ((source p.val).footprint.translate (R.shift p.val)).upper j + (depth axis : ℤ) ≤ ambient.upper j := by
    have h := R.transverse_margin p.val p.property j hj
    have hd := Int.ofNat_le.mpr ((hDepth axis).trans hLate)
    change ambient.lower j + (margin : ℤ) ≤ ((source p.val).footprint.translate (R.shift p.val)).lower j ∧
      ((source p.val).footprint.translate (R.shift p.val)).upper j + (margin : ℤ) ≤ ambient.upper j at h
    omega
  have hWallSource : (source p.val).NormalWallMargins (extrudedBox movie slot.lower slot.width ambient) (pad + (M : ℕ)) := by
    have hn := hNormal p.val p.property
    have hl := Int.ofNat_le.mpr hClearNormal
    simp only [PeriodicMovieClip.NormalWallMargins, PeriodicMovieClip.normalLength_cast, add_sub_cancel,
      PeriodicMovieClip.axis, PeriodicMovieClip.normalStart, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    exact ⟨hn.1.imp id (hl.trans), hn.2.imp id (hl.trans)⟩
  have hWall (b : Bool) :
      (if b then ((source p.val).translateFootprint (R.shift p.val)).atFace
        (slot.lower + (slot.width : ℤ) - (D.after p : ℤ)) (D.after p)
      else (source p.val).atFace slot.lower (D.before p)).NormalWallMargins
        (extrudedBox movie slot.lower slot.width ambient) (pad + (M : ℕ)) := by
    cases b
    · exact hWallSource
    · apply (PeriodicMovieClip.normalWallMargins_congr _ _ (C := (R.parked p.val)) (D := source p.val)
        rfl (R.normalSupport p.val p.property).1 (R.normalSupport p.val p.property).2).mpr hWallSource
  have hSourceNest (b : Bool) :
      (if b then (source p.val).footprint.translate (R.shift p.val) else (source p.val).footprint).IsNestedIn ambient := by
    cases b
    · exact hNest p.val p.property
    · exact R.nested p.val p.property
  obtain ⟨planePhase, basePhase, hBase, hBasePhase, hAvoid, build⟩ := select ambient window slot.lower slot.width (source p.val)
    (R.shift p.val) (D.before p) (D.after p) residue hHeightC hHeightMesh hSlotPeriod hOrder rfl
    (R.shift_periodic p.val p.property) (R.normal_fixed p.val p.property) (D.pairPeriod p) hTime hBefore hAfter
    (hSourceWidth p.val p.property) hMargin hMoved hSourceNest hWall hSpan
  refine ⟨window, planePhase, basePhase, hBase, hBasePhase, hAvoid, ?_⟩
  let helper (q : ι ⊕ σ) := continuingHelperAxis (own q) axis
  have hInfo (q : ι ⊕ σ) (hq : q ∈ live) :
      StationaryUnaryRod ambient (clip q) C rawBound clearance := by
    cases q with
    | inl q =>
      have hqI := Finset.mem_of_mem_erase (Finset.inl_mem_disjSum.mp hq)
      exact R.stationaryUnaryRod_state _ q hqI hLate
        ⟨hNest q hqI, hSize q hqI, hRawBound q hqI, hTrans q hqI, hNormal q hqI, hNonspan q hqI⟩
    | inr q => exact hFixed q (Finset.inr_mem_disjSum.mp hq)
  have hState := R.unary_state_guards (Int.ofNat_le.mpr hGap) hStart hObstacle (FixedRunParking.unaryOrder I p.val)
  have hPair : (live : Set (ι ⊕ σ)).Pairwise fun q u =>
      (rawRod q).SeparatedBy (rawRod u) (separation : ℤ) := by
    intro q hq u hu hne
    cases q with
    | inl q =>
      have hqI := Finset.mem_of_mem_erase (Finset.inl_mem_disjSum.mp hq)
      cases u with
      | inl u =>
        exact hState.1 hqI (Finset.mem_of_mem_erase (Finset.inl_mem_disjSum.mp hu))
          (fun h => hne (congrArg Sum.inl h))
      | inr u =>
        obtain ⟨hReg, hEq⟩ := hRegistered u (Finset.inr_mem_disjSum.mp hu)
        simpa only [hEq] using hState.2 q hqI (registered u) hReg
    | inr q =>
      have hqF := Finset.inr_mem_disjSum.mp hq
      cases u with
      | inl u =>
        obtain ⟨hReg, hEq⟩ := hRegistered q hqF
        have h := (hState.2 u (Finset.mem_of_mem_erase (Finset.inl_mem_disjSum.mp hu)) (registered q) hReg).symm
        simpa only [hEq] using h
      | inr u => exact hFixedPair hqF (Finset.inr_mem_disjSum.mp hu) (fun h => hne (congrArg Sum.inr h))
  have hSmall : (1 + growth : ℕ) ≤ separation := Nat.le_add_right _ _
  have hTarget (q : ι ⊕ σ) (hq : q ∈ live) :
      (rawRod q).SeparatedBy (source p.val).footprint ((1 + growth : ℕ) : ℤ) ∧
      (rawRod q).SeparatedBy (R.parked p.val).footprint ((1 + growth : ℕ) : ℤ) := by
    have hDown := Int.ofNat_le.mpr hSmall
    cases q with
    | inl q =>
      obtain ⟨hqP, hqI⟩ := Finset.mem_erase.mp (Finset.inl_mem_disjSum.mp hq)
      have he : R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) p.val = source p.val := by
        simp only [FixedRunParking.state, lt_irrefl, if_false]
      have hOld := hState.1 hqI p.property hqP
      change (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) q).footprint.SeparatedBy
        (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) p.val).footprint
        (separation : ℤ) at hOld
      rw [he] at hOld
      exact ⟨hOld.lower_gap hDown,
        (R.unary_destination_guard _ p.property hqI hqP.symm).symm.lower_gap
          (Int.ofNat_le.mpr (hSmall.trans hGap))⟩
    | inr q =>
      obtain ⟨hReg, hEq⟩ := hRegistered q (Finset.inr_mem_disjSum.mp hq)
      have hSrc := (hObstacle p.val p.property (registered q) hReg).symm
      have hDst := (R.clears_obstacles p.val p.property (registered q) hReg).symm
      rw [hEq] at hSrc hDst
      exact ⟨hSrc.lower_gap hDown, hDst.lower_gap (Int.ofNat_le.mpr (hSmall.trans hGap))⟩
  have hContact (q : ι ⊕ σ) (hq : q ∈ live)
      (ht : (rawRod q).lower axis = ambient.lower axis ∨ (rawRod q).upper axis = ambient.upper axis) :
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (rawRod q).upper axis - (rawRod q).lower axis := by
    have hAxis : axis = own q := by
      by_contra hn
      have h := (hInfo q hq).transverse axis hn
      have hPos := Int.ofNat_lt.mpr hClear
      change ambient.lower axis + (clearance : ℤ) ≤ (rawRod q).lower axis ∧
        (rawRod q).upper axis + (clearance : ℤ) ≤ ambient.upper axis at h
      rcases ht with hE | hE <;> omega
    cases q with
    | inl q =>
      have hqI := Finset.mem_of_mem_erase (Finset.inl_mem_disjSum.mp hq)
      obtain ⟨_, hLo, hHi, _, _⟩ := R.unary_state_literal_geometry (FixedRunParking.unaryOrder I p.val)
        q hqI clearance hLate (hNest q hqI) (hTrans q hqI)
      have hN := (R.unary_state_normalSupport (FixedRunParking.unaryOrder I p.val) q hqI).1
      change axis = (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) q).normal at hAxis
      rw [hN] at hAxis
      change (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) q).footprint.lower axis =
        ambient.lower axis ∨ (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) q).footprint.upper axis =
        ambient.upper axis at ht
      change ((pad + (M : ℕ) : ℕ) : ℤ) ≤
        (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) q).footprint.upper axis -
        (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) q).footprint.lower axis
      rw [hAxis, R.unary_state_width]
      rw [hAxis, hLo, hHi] at ht
      exact hContactSource q hqI ht
    | inr q =>
      change axis = (fixedClip q).normal at hAxis
      change (fixedClip q).footprint.lower axis = ambient.lower axis ∨ (fixedClip q).footprint.upper axis = ambient.upper axis at ht
      change ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip q).footprint.upper axis - (fixedClip q).footprint.lower axis
      rw [hAxis] at ht ⊢
      exact hContactFixed q (Finset.inr_mem_disjSum.mp hq) ht
  have hNear (q : ι ⊕ σ) (hq : q ∈ live) :=
    (hInfo q hq).alignment window (C + (M : ℕ)) hClearPad hC (hContact q hq)
  obtain ⟨E, hE, hGrowth, hEGrid, hEWidth, hEPair, hProtect, _, _, close⟩ :=
    build live rawRod own helper (fun q hq => (hInfo q hq).nested)
      (fun q hq => (hInfo q hq).minWidth)
      (fun q _ => (clip q).periodic) (fun q hq => (hInfo q hq).maxWidth)
      (fun q hq => (hInfo q hq).helper axis hClear)
      (fun q hq j _ => (hInfo q hq).nonspanning hClear j)
      (fun q hq j _ =>
        ⟨((hInfo q hq).walls j).1.imp id ((Int.ofNat_le.mpr hClearWall).trans),
          ((hInfo q hq).walls j).2.imp id ((Int.ofNat_le.mpr hClearWall).trans)⟩)
      (fun q hq => (hNear q hq).1) (fun q hq => (hNear q hq).2.1) (fun q hq => (hNear q hq).2.2) hPair hTarget
  have hCap (q : ι ⊕ σ) (hq : q ∈ live) :=
    (hInfo q hq).paddedCaps window (E q) growth rim (hE q hq).1 (hE q hq).2.1
      hClearGrowth hRimGrowth (hContact q hq) (hGrowth q hq)
  have hDis : Disjoint physical (live.biUnion fun q => (E q).finsetCells) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨i, hi, hOld⟩ := Finset.mem_biUnion.mp (hCovered hu)
    obtain ⟨q, hq, hNew⟩ := Finset.mem_biUnion.mp hv
    have hs : (rawRod q).SeparatedBy (obstacle i) (separation : ℤ) := by
      cases q with
      | inl q => exact hState.2 q (Finset.mem_of_mem_erase (Finset.inl_mem_disjSum.mp hq)) i (hActive hi)
      | inr q => exact hFixedNative q (Finset.inr_mem_disjSum.mp hq) i hi
    have hBaseGap : (0 : ℤ) + (growth : ℤ) + 0 ≤ (separation : ℤ) := by
      dsimp only [separation]
      push_cast
      omega
    have hd : (E q).SeparatedBy (obstacle i) 0 :=
      (hs.lower_gap hBaseGap).of_bounded_expansions (fun j => ⟨(hGrowth q hq j).1.le, (hGrowth q hq j).2.le⟩)
        (fun _ => by simp)
    exact Finset.disjoint_left.mp (hd.disjoint_finsetCells le_rfl) hNew hOld
  refine ⟨E, (fun q hq => ⟨(hE q hq).1, (hE q hq).2.1⟩), hGrowth,
    (fun q hq j hj => ⟨(hEGrid q hq j hj).1, (hEGrid q hq j hj).2.1⟩), (fun q hq => (hCap q hq).1),
    (fun q hq j hj => ⟨hEWidth q hq j hj, (hCap q hq).2.1 j hj⟩), (fun q hq => (hCap q hq).2.2),
    (fun q hq => ⟨helper q, (continuingHelperAxis_ne (own q) axis).2, (hE q hq).2.2.2.2.2.2⟩),
    hEPair, hProtect, hDis, ?_⟩
  intro ν N W H hFixedClear hWrap
  have hAvoid (q : ι ⊕ σ) (hq : q ∈ live) (v : ν) (hv : v ∈ N) :
      (E q).SeparatedBy (W v) 1 := by
    have hRaw : (rawRod q).SeparatedBy (W v) ((1 + growth : ℕ) : ℤ) := by
      cases q with
      | inl q => exact H.continuing_avoid q (Finset.inl_mem_disjSum.mp hq) v hv
      | inr q => exact hFixedClear q (Finset.inr_mem_disjSum.mp hq) v hv
    have hRaw' : (rawRod q).SeparatedBy (W v) (1 + (growth : ℤ) + 0) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_zero] using hRaw
    exact hRaw'.of_bounded_expansions (fun j => ⟨(hGrowth q hq j).1.le, (hGrowth q hq j).2.le⟩)
      (fun _ => by simp)
  have h := close N W physical H.native H.native_charge H.physical_wrapper H.physical_inside H.physical_charge
    H.native_grid H.source_avoid H.connected H.nonempty hAvoid hDis hWrap
  rw [D.arrivalExact p, D.departingExact p]
  exact h


end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniformReservedUnaryParkingSlot_withStationary_four_p2mProof_745708654c3f := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniformReservedUnaryParkingSlot_withStationary_four_p2mProof_745708654c3f
