-- Prove2me | solution 1 for ContinuousRectangleTilings.FixedApertureBentExit.nativePathBox_eligible
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:56:34.567626+00:00
-- url     : https://prove2.me/submissions/1806e457-f14d-468c-b708-addb398e67e4

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_de.hex_de.Def_RectangleTilingsStartingCollarTrimmedInput
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_70.hex_f5.Def_RectangleTilingsEarlyWallReserveCompression
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_8c.hex_2b.Thm_ContinuousRectangleTilings_FixedApertureBentExit_trackBoxes_eligible

/-! Jointly select private far columns after fixed-width native F/G exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton





theorem openCornerTurnAxis_ne_vertical (i : Fin 3) : openCornerTurnAxis i ≠ 2 := by
  fin_cases i <;> decide

theorem horizontal_eq_normal_or_turn {i : Fin 3} (hi : i ≠ 2) {j : Fin 3} (hj : j ≠ 2) :
    j = i ∨ j = openCornerTurnAxis i := by
  fin_cases i <;> fin_cases j <;> simp_all [openCornerTurnAxis]







namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T fat minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T fat minSpan turnMargin extra F f L s axis cut)





end FixedApertureBentExit



end ContinuousRectangleTilings

end

/-! Literal width and phase budgets for widened native delivery rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



/-- In either horizontal coordinate, the far room stands at the
original exit span or at that exit's actual turn endpoint. -/
theorem FixedApertureBentExit.farRoom_outward_near
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (hAxis : axis ≠ 2) (j : Fin 3) (hj : j ≠ 2) :
    let a := openCornerAnchor F s
    let R := placedGridRoom T X.far
    let z := if j = axis then (openCornerReach f L j : ℤ) + X.native.span else cut + X.turn
    if s j then R.upper j = a j - z else R.lower j = a j + z := by
  intro a R z
  rcases horizontal_eq_normal_or_turn hAxis hj with h | h
  · subst j
    have hp := X.native.profile.end_face
    have hs' := X.same axis (openCornerTurnAxis_ne axis).symm
    cases hs : s axis <;>
      simp [R, z, a, placedGridRoom, hs', openCornerGridExitLink, openCornerBox, hs] at hp ⊢ <;> omega
  · subst j
    have hp := X.turn_plane
    have hn := openCornerTurnAxis_ne axis
    cases hs : s (openCornerTurnAxis axis) <;>
      simp [R, z, a, hn, hs] at hp ⊢ <;> omega





end ContinuousRectangleTilings

end

/-! The early raw F/G and literal arm cuts qualify for the fixed wall reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000

namespace ContinuousRectangleTilings



theorem EarlyWallReserve.openCornerBox_eligible (A R : HalfOpenLatticeBox 3)
    (anchor : Site 3) (side : Fin 3 → Bool) (lo hi : Site 3) (reserve : ℤ)
    (hNear : ∀ j, if side j then anchor j = A.upper j ∨ anchor j < A.upper j - reserve
      else anchor j = A.lower j ∨ A.lower j + reserve < anchor j)
    (hFar : ∀ j, if side j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hNested : (openCornerBox anchor side lo hi).IsNestedIn R)
    (hLo : ∀ j, lo j = 0 ∨ reserve < lo j) (hHi : ∀ j, hi j = 0 ∨ reserve < hi j)
    (hReserve : 0 ≤ reserve) : EligibleBox A (openCornerBox anchor side lo hi) reserve := by
  intro j
  have hNear' := hNear j
  have hFar' := hFar j
  have hNest := hNested j
  have hl := hLo j
  have hu := hHi j
  unfold EligibleCut
  cases hs : side j
  · simp only [hs, Bool.false_eq_true, if_false, openCornerBox] at hNear' hFar' hNest ⊢
    constructor
    · rcases hNear' with hn | hn <;> rcases hl with he | he <;> omega
    · rcases hNear' with hn | hn <;> rcases hu with he | he <;> omega
  · simp only [hs, if_true, openCornerBox] at hNear' hFar' hNest ⊢
    constructor
    · rcases hNear' with hn | hn <;> rcases hu with he | he <;> omega
    · rcases hNear' with hn | hn <;> rcases hl with he | he <;> omega



theorem FixedApertureBentExit.literalArmCore_eligible
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (A R : HalfOpenLatticeBox 3) (reserve : ℤ) (hReserve : 0 ≤ reserve)
    (hPad : reserve < (pad : ℤ)) (hF : ∀ j, reserve < (f j : ℤ)) (hL : ∀ j, f j ≤ L j)
    (hNear : ∀ j, let a := openCornerAnchor F s
      if s j then a j = A.upper j ∨ a j < A.upper j - reserve else a j = A.lower j ∨ A.lower j + reserve < a j)
    (hFar : ∀ j, if s j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hNest : X.native.literalArmCore.IsNestedIn R) : EarlyWallReserve.EligibleBox A X.native.literalArmCore reserve := by
  unfold StackedPhysicalExit.literalArmCore
  apply EarlyWallReserve.openCornerBox_eligible A R _ s _ _ reserve hNear hFar hNest _ _ hReserve
  · intro j
    by_cases hj : j = axis
    · subst j
      rw [if_pos (rfl : axis = axis)]
      change (if axis = 0 then (f 0 : ℤ) else L 1) = 0 ∨ reserve < (if axis = 0 then (f 0 : ℤ) else L 1)
      by_cases h : axis = 0
      · exact Or.inr (by simpa only [if_pos h] using hF 0)
      · exact Or.inr (by simpa only [if_neg h] using (hF 1).trans_le (Int.ofNat_le.mpr (hL 1)))
    · rw [if_neg hj]
      have h := (X.transverse j hj).1
      have hm : pad ≤ X.native.offset j := (Nat.le_add_right _ _).trans h
      exact Or.inr (hPad.trans_le (Int.ofNat_le.mpr hm))
  · intro j
    by_cases hj : j = axis
    · subst j
      rw [if_pos (rfl : axis = axis)]
      have h : f axis ≤ openCornerReach f L axis := by
        fin_cases axis
        · exact hL 0
        · exact Nat.le_add_left _ _
        · exact hL 2
      exact Or.inr ((hF axis).trans_le (Int.ofNat_le.mpr h))
    · rw [if_neg hj]
      have h := (X.transverse j hj).1
      have hm := Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans h : pad ≤ X.native.offset j)
      exact Or.inr (by omega)

end ContinuousRectangleTilings

/-! Extend the actual chart atlas by its two ambient walls and keep every eligible endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings



theorem EarlyWallReserve.eligibleBox_of_inset {d : ℕ} {A R : HalfOpenLatticeBox d} {reserve : ℤ}
    (h : ∀ j, A.lower j + reserve < R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j < A.upper j - reserve) :
    EligibleBox A R reserve := by
  intro j
  obtain ⟨hl, ho, hu⟩ := h j
  exact ⟨Or.inr (Or.inr ⟨hl, ho.trans_lt hu⟩), Or.inr (Or.inr ⟨hl.trans_le ho, hu⟩)⟩

namespace EarlyWallReserve











end EarlyWallReserve

end ContinuousRectangleTilings

end

/-! Late landing planes and literal trimmed inputs respect the early wall reserve. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



/-- The common delivery cut is farther in than the already inset far room.
The delivery column uses the room's core on both tangent axes. -/
theorem nativeDeliveryAndLanding_eligible
    (A R : HalfOpenLatticeBox 3) (T wing : ℕ) (p : Site 3) (side : Bool)
    (plane reserve : ℤ)
    (hOld : ∀ j, A.lower j + reserve < (placedGridRoom T p).lower j ∧
      (placedGridRoom T p).upper j < A.upper j - reserve)
    (hBefore : (placedGridRoom T p).IsNestedIn (nativeBeforeLanding R side plane))
    (hFar : if side then A.lower 2 + reserve < R.lower 2 else R.upper 2 < A.upper 2 - reserve)
    (hLand : ∀ j ≠ (2 : Fin 3), A.lower j + reserve < (nativeLandingRoom R T wing p side plane).lower j ∧
      (nativeLandingRoom R T wing p side plane).upper j < A.upper j - reserve)
    (hColumn : ∀ j, (nativeDeliveryColumn (nativeBeforeLanding R side plane) T p side).lower j ≤
      (nativeDeliveryColumn (nativeBeforeLanding R side plane) T p side).upper j)
    (hLanding : ∀ j, (nativeLandingRoom R T wing p side plane).lower j ≤
      (nativeLandingRoom R T wing p side plane).upper j) :
    EarlyWallReserve.EligibleBox A (nativeDeliveryColumn (nativeBeforeLanding R side plane) T p side) reserve ∧
    EarlyWallReserve.EligibleBox A (nativeLandingRoom R T wing p side plane) reserve := by


  have hRoom := hOld 2
  have hBefore' := hBefore 2
  have hLanding' := hLanding 2
  have hnT := Int.natCast_nonneg T
  have hPlane : A.lower 2 + reserve < plane ∧ plane < A.upper 2 - reserve := by
    cases hs : side <;>
      simp only [hs, Bool.false_eq_true, if_true, if_false, nativeBeforeLanding,
        nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_self] at hFar hLanding' hBefore' <;> omega
  constructor
  · apply EarlyWallReserve.eligibleBox_of_inset
    intro j
    refine ⟨?_, hColumn j, ?_⟩
    all_goals
      by_cases hj : j = (2 : Fin 3)
      · subst j
        cases hs : side <;>
          simp only [Bool.false_eq_true, if_false, if_true, nativeDeliveryColumn, nativeDeliveryEnd,
            nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, Function.update_self] <;> omega
      · have h := hOld j
        simp only [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
          placedGridCore, placedGridRoom] at h ⊢
        omega
  · apply EarlyWallReserve.eligibleBox_of_inset
    intro j
    refine ⟨?_, hLanding j, ?_⟩
    all_goals
      by_cases hj : j = (2 : Fin 3)
      · subst j
        cases hs : side <;>
          simp only [hs, Bool.false_eq_true, if_false, if_true, nativeLandingRoom,
            HalfOpenLatticeBox.axisSlab, Function.update_self] at hFar ⊢ <;> omega
      · first | exact (hLand j hj).1 | exact (hLand j hj).2

end ContinuousRectangleTilings

/-! The wall-reserve readback of the exact seven physical native path pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open EarlyWallReserve RectilinearNetworkSkeleton

theorem FixedApertureBentExit.nativePathBox_eligible_p2mProof_ac59a0dbcb18
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (A R : HalfOpenLatticeBox 3) (wing : ℕ) (plane reserve : ℤ)
    (hAxis : axis ≠ 2) (hReserve : 0 ≤ reserve) (hPad : reserve < (pad : ℤ)) (hF : ∀ j, reserve < (f j : ℤ))
    (hL : ∀ j, f j ≤ L j) (hCut : reserve < cut)
    (hNear : ∀ j, let a := openCornerAnchor F s
      if s j then a j = A.upper j ∨ a j < A.upper j - reserve else a j = A.lower j ∨ A.lower j + reserve < a j)
    (hFar : ∀ j, if s j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hIn : X.nativePathCore R wing plane ⊆ R.finsetCells)
    (hPositive : ∀ k j, (X.nativePathBox R wing plane k).lower j < (X.nativePathBox R wing plane k).upper j)
    (hOldSide : ∀ x ∈ (placedGridRoom T X.far).finsetCells, if s 2 then plane ≤ x 2 else x 2 < plane)
    (hTangent : ∀ j ≠ (2 : Fin 3),
      A.lower j + reserve < (nativeLandingRoom R T wing X.far (s 2) plane).lower j ∧
      (nativeLandingRoom R T wing X.far (s 2) plane).upper j < A.upper j - reserve) :
    ∀ k, EligibleBox A (X.nativePathBox R wing plane k) reserve := by
  let B := X.nativePathBox R wing plane
  let Q := placedGridRoom T X.far
  have hN (k : Fin 7) : (B k).IsNestedIn R := by
    apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hPositive k)
    apply Finset.Subset.trans _ hIn
    rw [← X.nativePathBox_cover R wing plane]
    exact Finset.subset_biUnion_of_mem (fun v => (B v).finsetCells) (Finset.mem_univ k)
  have hQ : Q.IsNestedIn R := hN 4
  have hQP (j : Fin 3) : Q.lower j < Q.upper j := hPositive 4 j
  have hLower : Q.lower ∈ Q.finsetCells := (Q.mem_finsetCells_iff _).mpr fun j => ⟨le_rfl, hQP j⟩
  let qtop (j : Fin 3) := Q.upper j - 1
  have hUpper : qtop ∈ Q.finsetCells := (Q.mem_finsetCells_iff _).mpr fun j => by
    have h := hQP j
    change Q.lower j ≤ Q.upper j - 1 ∧ Q.upper j - 1 < Q.upper j
    omega
  have hBefore : Q.IsNestedIn (nativeBeforeLanding R (s 2) plane) := by
    intro j
    have h := hQ j
    by_cases he : j = (2 : Fin 3)
    · subst j
      have hl := hOldSide Q.lower hLower
      have hu := hOldSide qtop hUpper
      dsimp only [qtop] at hu
      cases hs : s 2 <;> simp [nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, hs] at hl hu ⊢ <;> omega
    · simpa only [nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using h
  have hTracks := X.trackBoxes_eligible A R reserve hReserve hPad hF hL hCut hNear hFar (by
    intro k
    fin_cases k
    · exact hN 1
    · exact hN 2
    · exact hN 3
    · exact hN 4)
  have hQNear (j : Fin 3) : if s j then Q.upper j + reserve < openCornerAnchor F s j
      else openCornerAnchor F s j + reserve < Q.lower j := by
    by_cases hj : j = (2 : Fin 3)
    · subst j
      have hn : (2 : Fin 3) ≠ axis := hAxis.symm
      have hs := X.same 2 (openCornerTurnAxis_ne_vertical axis).symm
      obtain ⟨hl, hu, _, _⟩ := X.native.profile.transverse 2 hn
      have hoff := Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans (X.transverse 2 hn).1 : pad ≤ X.native.offset 2)
      cases he : s 2 <;>
        simp [Q, placedGridRoom, hs, openCornerGridExitLink, openCornerBox,
          he, hn] at hl hu ⊢ <;> omega
    · have h := X.farRoom_outward_near hAxis j hj
      have hReach : f j ≤ openCornerReach f L j := by
        fin_cases j
        · exact hL 0
        · exact Nat.le_add_left _ _
        · exact hL 2
      have hw := Int.ofNat_le.mpr hReach
      have hf := hF j
      have ht := Int.natCast_nonneg X.turn
      have hs := Int.natCast_nonneg X.native.span
      cases he : s j <;>
        simp only [Q, he, Bool.false_eq_true, if_true, if_false] at h ⊢ <;>
        split_ifs at h <;> omega
  have hInset (j : Fin 3) : A.lower j + reserve < Q.lower j ∧ Q.upper j < A.upper j - reserve := by
    have hn := hNear j
    have hf := hFar j
    have hq := hQ j
    have ha := hQNear j
    cases he : s j <;> simp only [he, Bool.false_eq_true, if_false, if_true] at hn hf ha <;>
      rcases hn with hn | hn <;> omega
  have hDel := nativeDeliveryAndLanding_eligible A R T wing X.far (s 2) plane reserve
    hInset hBefore (hFar 2) hTangent (fun j => (hPositive 5 j).le) (fun j => (hPositive 6 j).le)
  intro k
  fin_cases k
  · exact X.literalArmCore_eligible A R reserve hReserve hPad hF hL hNear hFar (hN 0)
  · exact hTracks 0
  · exact hTracks 1
  · exact hTracks 2
  · exact hTracks 3
  · exact hDel.1
  · exact hDel.2

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.FixedApertureBentExit.nativePathBox_eligible_p2mProof_ac59a0dbcb18 := @ContinuousRectangleTilings.FixedApertureBentExit.nativePathBox_eligible_p2mProof_ac59a0dbcb18
