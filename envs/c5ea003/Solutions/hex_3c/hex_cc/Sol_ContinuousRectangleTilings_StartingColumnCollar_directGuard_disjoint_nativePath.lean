-- Prove2me | solution 1 for ContinuousRectangleTilings.StartingColumnCollar.directGuard_disjoint_nativePath
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:46:00.90525+00:00
-- url     : https://prove2.me/submissions/cda5d09f-d62a-4322-9411-f19e38827c52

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! The direct starting exits avoid the actual remaining G terminal and its bent path. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Every literal starting collar cell lies below its selected y edge
in the corner chart, even on a reflected wall. -/
theorem StartingColumnCollar.directBase_turn_coordinate_lt
    (C : StartingColumnCollar) {x : Site 3} (hx : x ∈ C.directBase) :
    openCornerCoordinate C.anchor C.reflected x 1 <
      (C.footprintWidth 1 : ℤ) + (C.collarWidth 0 : ℤ) := by
  have hw := Int.natCast_nonneg (C.collarWidth 0)
  simp only [directBase, Finset.mem_union, face, corner, Matrix.cons_val_zero, Matrix.cons_val_one,
    mem_openCornerRect, Nat.cast_add] at hx
  omega

theorem StartingColumnCollar.remainingG_free_coordinate_lt
    (C : StartingColumnCollar) {x : Site 3} (hx : x ∈ C.remainingG) :
    openCornerCoordinate C.anchor C.reflected x 0 < (C.footprintWidth 0 : ℤ) := by
  simp only [remainingG, Finset.mem_union, far, Matrix.cons_val_zero, Matrix.cons_val_one,
    mem_openCornerRect, Nat.cast_add] at hx
  omega

/-- A direct source's clearance from the original footprint excludes
the remaining G slabs, and the turn coordinate excludes the G track.
The actual wide landing only spends the explicitly available wing. -/
theorem StartingColumnCollar.directGuard_disjoint_nativePath_p2mProof_a5df2bcbdc57
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3}
    {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (R Q : HalfOpenLatticeBox 3) (wing : ℕ) (plane guard clear : ℤ)
    (hClear : guard ≤ clear)
    (hY : (f 1 : ℤ) + (w 0 : ℤ) + guard ≤ L 1)
    (hWing : (L 1 : ℤ) + (wing : ℤ) ≤ (openCornerReach f L 1 : ℤ) + X.native.span + T)
    (hQ : ∀ j, Q.lower j < Q.upper j) :
    let a := openCornerAnchor F s
    let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
    Q.finsetCells ⊆ C.directBase →
    (if s 0 then Q.upper 0 + clear ≤ C.original.footprint.lower 0
      else C.original.footprint.upper 0 + clear ≤ Q.lower 0) →
    Disjoint (C.remainingG ∪ X.nativePathCore R wing plane) (Q.guardNeighborhood guard).finsetCells := by
  intro a C hIn hAway
  have hLo : Q.lower ∈ Q.finsetCells :=
    (Q.mem_finsetCells_iff _).mpr fun j => ⟨le_rfl, hQ j⟩
  have hHi : (fun j => Q.upper j - 1) ∈ Q.finsetCells :=
    (Q.mem_finsetCells_iff _).mpr fun j => ⟨by have := hQ j; omega, by omega⟩
  have hOutside {x : Site 3} (hx : x ∈ (Q.guardNeighborhood guard).finsetCells) :
      (f 0 : ℤ) ≤ openCornerCoordinate a s x 0 ∧ openCornerCoordinate a s x 1 < (L 1 : ℤ) := by
    have hx := ((Q.guardNeighborhood guard).mem_finsetCells_iff _).mp hx
    have h0 := hx 0
    have h1 := hx 1
    change Q.lower 0 - guard ≤ x 0 ∧ x 0 < Q.upper 0 + guard at h0
    change Q.lower 1 - guard ≤ x 1 ∧ x 1 < Q.upper 1 + guard at h1
    have hl := C.directBase_turn_coordinate_lt (hIn hLo)
    have hu := C.directBase_turn_coordinate_lt (hIn hHi)
    change openCornerCoordinate a s Q.lower 1 < (f 1 : ℤ) + (w 0 : ℤ) at hl
    change openCornerCoordinate a s (fun j => Q.upper j - 1) 1 < (f 1 : ℤ) + (w 0 : ℤ) at hu
    constructor
    · cases hs : s 0 <;>
        simp [C, StartingColumnCollar.original, openCornerArenas, openCornerRect, openCornerBox,
          openCornerCoordinate, hs] at hAway ⊢ <;> omega
    · cases hs : s 1 <;> simp [openCornerCoordinate, hs] at hl hu ⊢ <;> omega
  have hReach : (L 1 : ℤ) ≤ openCornerReach f L 1 := by
    simp [openCornerReach]
  have hEnd := X.native.profile.end_face
  change (if s 1 then (placedGridRoom T X.native.site).upper 1 = X.native.outerLink.lower 1
    else X.native.outerLink.upper 1 = (placedGridRoom T X.native.site).lower 1) at hEnd
  have hSame : X.far 1 = X.native.site 1 := X.same 1 (by decide)
  have hr (q : Site 3) (hq : q 1 = X.native.site 1) {x : Site 3}
      (hx : (placedGridRoom T q).lower 1 ≤ x 1 ∧ x 1 < (placedGridRoom T q).upper 1) :
      (L 1 : ℤ) ≤ openCornerCoordinate a s x 1 := by
    cases hs : s 1 <;>
      simp [placedGridRoom, hq, StackedPhysicalExit.outerLink, openCornerGridExitLink, a,
        openCornerCoordinate, openCornerBox, hs] at hx hEnd ⊢ <;> omega
  have hPath {x : Site 3} (hx : x ∈ X.nativePathCore R wing plane) :
      (L 1 : ℤ) ≤ openCornerCoordinate a s x 1 := by
    simp only [FixedApertureBentExit.nativePathCore, Finset.mem_union, StackedPhysicalExit.bentTrackCells] at hx
    rcases hx with ((h | (((h | h) | h) | h)) | h) | h
    · simpa [StackedPhysicalExit.literalArmCore, a] using ((mem_openCornerBox _ _ _ _ _).mp h 1).1
    · have he := (mem_openCornerBox _ _ _ _ _).mp h 1
      exact hReach.trans (by simpa [StackedPhysicalExit.outerLink, openCornerGridExitLink, a] using he.1)
    · exact hr X.native.site rfl ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp h 1)
    · apply hr X.native.site rfl
      have he := (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp h 1
      simpa [openCornerTurnAxis, placedGridBend, HalfOpenLatticeBox.axisSlab] using he
    · exact hr X.far hSame ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp h 1)
    · apply hr X.far hSame
      have he := (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp h 1
      have hT := Int.natCast_nonneg T
      simp [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, placedGridRoom, placedGridCore] at he ⊢
      omega
    · have he := (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp h 1
      cases hs : s 1 <;>
        simp [nativeLandingRoom, HalfOpenLatticeBox.axisSlab, placedGridCore, placedGridRoom, a, hSame,
          StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerCoordinate, openCornerBox, hs]
          at he hEnd ⊢ <;> omega
  apply Finset.disjoint_left.mpr
  intro x hx hQx
  have ⟨h0, h1⟩ := hOutside hQx
  rcases Finset.mem_union.mp hx with hG | hP
  · exact (not_lt_of_ge h0) (C.remainingG_free_coordinate_lt hG)
  · exact (not_lt_of_ge (hPath hP)) h1

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.StartingColumnCollar.directGuard_disjoint_nativePath_p2mProof_a5df2bcbdc57 := @ContinuousRectangleTilings.StartingColumnCollar.directGuard_disjoint_nativePath_p2mProof_a5df2bcbdc57
