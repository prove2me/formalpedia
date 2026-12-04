-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_preparedStartingReceiver_bounded_with_padded_budget_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:54:50.854576+00:00
-- url     : https://prove2.me/submissions/fe7768ea-bf2a-4494-8097-34caf4b7d623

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_f8.hex_7b.Def_RectangleTilingsStartingCollarLandingChart
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_a3.hex_00.Def_RectangleTilingsNativeArmRoof
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_64.hex_50.Thm_ContinuousRectangleTilings_nativeLanding_restored_eq_sdiff
import Theorems.hex_5f.hex_37.Thm_ContinuousRectangleTilings_FixedApertureBentExit_exists_startingLandingPlacement_bounded_with_padded_budget
import Theorems.hex_73.hex_fc.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_chosenStartingReceiver_withSlack_three

/-! Exact projected partition for a native starting receiver. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Adding the two complete periodic cores to the original G terminal
recovers the full direct collar together with the two ordinary G pieces. -/
theorem StartingColumnCollar.gTerminal_union_directCore (C : StartingColumnCollar)
    (hY : C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1)
    (hZ : C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    C.original.gTerminal ∪ C.directCore = C.directBase ∪ C.remainingG := by
  rw [← C.directInput_union_remainingG hY hZ]
  calc
    (C.directInput ∪ C.remainingG) ∪ C.directCore =
        (C.directInput ∪ C.directCore) ∪ C.remainingG := by ac_rfl
    _ = C.directBase ∪ C.remainingG := by
      rw [directInput, Finset.sdiff_union_of_subset C.directCore_subset]

/-- The starting projected receiver omits the literal F terminal, complete
direct collar, and two remaining G pieces, as well as the ordinary periodic
native path core. -/
theorem FixedApertureBentExit.startingNativeExterior_eq_sdiff
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (lo hi : Site 3) (wing : ℕ) (z : ℤ) (fat : ℕ) (w u : Fin 2 → ℕ)
    (hT : 0 < T) (hFT : fat ≤ T) (hPad : fat ≤ pad) (hF : fat ≤ f 1)
    (hFL : f 0 + fat ≤ L 0) (hL : ∀ j, f j ≤ L j)
    (hLo : ∀ j, lo j ≤ 0) (hHi : ∀ j, (openCornerReach f L j : ℤ) ≤ hi j)
    (hZ : (f 2 : ℤ) ≤ z) (hY : f 1 + w 0 ≤ L 1) (hZ' : f 2 + w 1 ≤ L 2) :
    let anchor := openCornerAnchor F s
    let R := openCornerBox anchor s lo hi
    let level := physicalChartCut anchor s 2 z
    let before := nativeBeforeLanding R (s 2) level
    let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
      (fun _ => X.native) (fun _ => X.far) wing level
    let domain := cohortCommonExterior R Finset.univ plain
    let sleeve := (nativeExitArm anchor s f L 1).finsetCells \ X.native.literalArmCore.finsetCells
    let C : StartingColumnCollar := ⟨anchor, s, f, L, w, u⟩
    Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells
      (OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L : Set (Site 3)) →
    (domain ∪ sleeve) \ C.directCore =
      R.finsetCells \ ((C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG) ∪
        X.nativePathCore R wing level) := by
  intro anchor R level before plain domain sleeve C hSafe
  have hMode (j : Fin 3) :
      OpenCornerExteriorMode.startingParked.hasExit j ↔ ∃ _ : Unit, (1 : Fin 3) = j := by
    fin_cases j <;> simp [OpenCornerExteriorMode.hasExit, eq_comm]
  have hExact := nativeLanding_restored_eq_sdiff banned
    OpenCornerExteriorMode.startingParked F f L s (fun _ : Unit => (1 : Fin 3)) (fun _ => cut)
    (fun _ => X) lo hi wing z fat hT hFT hPad hF hFL hL hLo hHi hZ
    (fun _ _ _ => Subsingleton.elim _ _) hMode (fun _ => hSafe)
  change domain ∪ Finset.univ.biUnion (fun _ : Unit => sleeve) =
    R.finsetCells \ (OpenCornerExteriorMode.startingParked.nativeTerminals anchor s f L ∪
      Finset.univ.biUnion (fun _ : Unit => X.nativePathCore R wing level)) at hExact
  have hPlain : domain ∪ sleeve = R.finsetCells \ ((C.original.footprint.finsetCells ∪
      C.original.gTerminal) ∪ X.nativePathCore R wing level) := by
    change domain ∪ sleeve = R.finsetCells \ (OpenCornerExteriorMode.startingParked.nativeTerminals anchor s f L ∪
      X.nativePathCore R wing level)
    simpa only [Finset.univ_unique, Finset.singleton_biUnion] using hExact
  rw [hPlain, sdiff_sdiff]
  have hUnion : ((C.original.footprint.finsetCells ∪ C.original.gTerminal) ∪
        X.nativePathCore R wing level) ∪ C.directCore =
      ((C.original.footprint.finsetCells ∪ C.directBase) ∪ C.remainingG) ∪ X.nativePathCore R wing level := calc
    _ = (C.original.footprint.finsetCells ∪ (C.original.gTerminal ∪ C.directCore)) ∪
        X.nativePathCore R wing level := by ac_rfl
    _ = _ := by rw [C.gTerminal_union_directCore hY hZ', ← Finset.union_assoc]
  exact congrArg (fun S : Finset (Site 3) => R.finsetCells \ S) hUnion

end ContinuousRectangleTilings

end

/-! An actual prepared starting receiver on the common wide native grid. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Round the native enclosure and choose the three starting collar offsets
from its actual endpoint atlas. The projected receiver respects an arbitrarily
larger common grid aperture and the eventual receiving cell of that grid. -/
theorem TwoAxisCondition.exists_preparedStartingReceiver_bounded_with_padded_budget_three_p2mProof_859ce401513a
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum periodicFat : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
        {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
        {s : Fin 3 → Bool} {cut : ℤ}
        (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
        (G : HalfOpenLatticeBox 3) (coarse : Site 3) (enlargement aperture landingDepth outerDepth margin : ℕ)
        (need : Fin 3 → ℕ) (slack : ℕ),
      let anchor := openCornerAnchor F s
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      let travel := extra + 4 * T + landingDepth
      fat ≤ aperture → aperture ≤ T → aperture ≤ pad → 0 < turnMargin →
      (∀ j, aperture ≤ f j ∧ periodicFat ≤ f j ∧ periodicFat ≤ need j) →
      (∀ j, f j + need j + endpointAvoidanceWidth 24 M fat + (aperture + slack) ≤ L j) →
      (∀ j, F.upper j - F.lower j = (f j : ℤ)) → aperture ≤ X.native.span →
      ((openCornerReach f L 0 : ℤ) + (aperture : ℤ) ≤ cut ∧
        cut + X.turn + 3 * (T : ℤ) ≤ (openCornerReach f L 0 : ℤ) + extra) →
      (∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (coarse j) ∧ X.far j ∉ banned j) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F) T j ⊆ banned j) →
      0 < margin → a * M + gap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      (∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach f L j : ℤ) + aperture) →
      (∀ j ≠ (2 : Fin 3), let r := (openCornerReach f L j : ℤ)
        let x := if j = (1 : Fin 3) then r + (X.native.span : ℤ) else cut + (X.turn : ℤ)
        r + (aperture : ℤ) + wing ≤ x + (T : ℤ) ∧ x + 2 * (T : ℤ) + wing + aperture ≤ r + extra) →
      (∀ j, openCornerAmbientLo anchor s G j = 0 ∨ openCornerAmbientLo anchor s G j ≤ -(aperture : ℤ) - (mesh : ℤ)) →
      (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (aperture : ℤ) + (mesh : ℤ) +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor s G j) →
      ∃ lo hi : Site 3, ∃ z : ℤ, ∃ w u : Fin 2 → ℕ,
        let R := openCornerBox anchor s lo hi
        let plane := physicalChartCut anchor s 2 z
        let free := nativeFreeCornerWindow R (s 2) margin
        let C : StartingColumnCollar := ⟨anchor, s, f, L, w, u⟩
        let widths (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
        let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
          (fun _ => X.native) (fun _ => X.far) wing plane
        let sleeve := (nativeExitArm anchor s f L 1).finsetCells \ X.native.literalArmCore.finsetCells
        let V := (cohortCommonExterior R Finset.univ plain ∪ sleeve) \ C.directCore
        let land := nativeLandingRoom R T wing X.far (s 2) plane
        let before := nativeBeforeLanding R (s 2) plane
        let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L : Set (Site 3)) ∪
          (X.native.bentTrackCells X.far 0 : Set (Site 3))
        R.IsNestedIn G ∧ (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G ∧
        (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor s j (hi j)) ∧
        (∀ j, lo j = openCornerAmbientLo anchor s G j ∨ (mesh : ℤ) ∣ physicalChartCut anchor s j (lo j)) ∧
        (∀ j ≠ (2 : Fin 3), R.lower j ≤ (placedGridRoom mesh coarse).lower j ∧
          (placedGridRoom mesh coarse).upper j ≤ R.upper j) ∧
        (T : ℤ) ∣ plane ∧ R.lower 2 < plane ∧ plane < R.upper 2 ∧
        (∀ j, lo j ≤ 0) ∧ (∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j) ∧
        (∀ j, (lo j = 0 ∧ openCornerAmbientLo anchor s G j = 0) ∨ lo j + (aperture : ℤ) ≤ 0) ∧
        (∀ j, R.upper j - R.lower j ≤ (openCornerReach f L j : ℤ) + travel + 2 * (aperture : ℤ) + 2 * mesh) ∧
        (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (aperture : ℤ) ≤ hi j) ∧
        (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ land.lower j ∧
          land.upper j + (margin : ℤ) ≤ R.upper j) ∧
        (∀ x ∈ old, if s 2 then plane + 1 ≤ x 2 else x 2 + 1 < plane) ∧
        (placedGridRoom T X.far).IsNestedIn before ∧
        (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 ∧
        Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old ∧
        (if s 2 then (landingDepth : ℤ) ≤ plane - R.lower 2 else
          (landingDepth : ℤ) ≤ R.upper 2 - plane) ∧
        u 0 = u 1 ∧ (∀ j, need j ≤ widths j ∧ (M : ℕ) ∣ widths j ∧ f j + widths j + (fat + slack) ≤ L j) ∧
        (∀ j ≠ (2 : Fin 3), free.lower j = R.lower j ∧ free.upper j = R.lower j + (margin : ℤ)) ∧
        V = R.finsetCells \ ((C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG) ∪
          X.nativePathCore R wing plane) ∧
        ∀ receiver : HalfOpenLatticeBox 3,
          (∀ j ≠ (2 : Fin 3), (((((22 * 22) ^ 3 + 27) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
            min (free.upper j) (receiver.upper j) - max (free.lower j) (receiver.lower j)) →
          ∃ Y : ExteriorReceiver Q M a K gap R,
            Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = height ∧
            (∀ j ≠ (2 : Fin 3), receiver.lower j ≤ Y.frame.frame.box.lower j ∧
              Y.frame.frame.box.upper j ≤ receiver.upper j) ∧
            FiniteRegionTiling Q (V ∪ Y.output) ∧ finiteRegionCharge Q Y.output = -finiteRegionCharge Q V := by
  obtain ⟨D, hD, solve⟩ := hQ.exists_chosenStartingReceiver_withSlack_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, periodicFat, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, periodicFat, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ := solve a ha hPhase
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hg hH J _ banned T pad minSpan turnMargin extra F f L s cut X G coarse enlargement
    aperture landingDepth outerDepth margin need slack anchor wing mesh travel hA hFT hPad hTurnPos hF hReserve hSize hSpan
    hTurn hLabel hBlocked hMargin hLandingDepth hMarginDepth hMeshMargin hRes hLocal hNear hHigh
  have hAp := hFat.trans_le hA
  have hApF (j : Fin 3) : aperture ≤ f j ∧ f j + aperture ≤ L j := by
    have h := hReserve j
    exact ⟨(hF j).1, by omega⟩
  obtain ⟨lo, hi, z, hNest, hOut, hHiPhase, hLoPhase, hOuter, hLand, hExactNear, hRWidth, hPaddedBudget, hLo, hHi, hZ, hDepth,
    hPlane, hPL, hPU, hNearSite, hFarSite, hBand, hRoom, hRoomDepth, hSafe, hGrid, hPlainDepth,
    hStrict, hWidth⟩ := X.exists_startingLandingPlacement_bounded_with_padded_budget G coarse enlargement aperture landingDepth outerDepth margin
      hAp hFT hPad hTurnPos hApF hSize hSpan hTurn hLabel hBlocked hMargin hMarginDepth hMeshMargin hRes hLocal hNear hHigh
  have hSmallReserve (j : Fin 3) : f j + need j + endpointAvoidanceWidth 24 M fat + (fat + slack) ≤ L j := by
    have h := hReserve j
    omega
  have hDepth' : z + ((a * M + gap : ℕ) : ℤ) ≤ hi 2 := by
    have hCast := Int.ofNat_le.mpr hLandingDepth
    omega
  let R := openCornerBox anchor s lo hi
  let plane := physicalChartCut anchor s 2 z
  let land := nativeLandingRoom R T wing X.far (s 2) plane
  have hLand' (j : Fin 3) (hj : j ≠ 2) : R.lower j < land.lower j ∧ land.upper j < R.upper j := by
    have h := hLand j hj
    change R.lower j + (margin : ℤ) ≤ land.lower j ∧ land.upper j + (margin : ℤ) ≤ R.upper j at h
    have hm := Int.natCast_pos.mpr hMargin
    exact ⟨by omega, by omega⟩
  obtain ⟨w, u, hSame, hOffsets, hFree, hPositive⟩ := solve gap height hg hH X lo hi wing z need slack margin
    (hAp.trans_le hFT) (hAp.trans_le hSpan) (hA.trans hFT) (hA.trans hPad) (hA.trans (hF 1).1)
    (fun j => ⟨hAp.trans_le (hF j).1, (hF j).2⟩) hSmallReserve hLo hHi hZ hDepth'
    (by have h := hTurn.1; omega) hNearSite hFarSite hBand hPL hPU hLand'
    hRoom hRoomDepth hSafe
    (fun j x y hx hy hxy => (Int.ofNat_le.mpr hA).trans (hGrid j x y hx hy hxy))
    (fun x hx => by
      have h := hPlainDepth x hx
      have hh := Int.ofNat_le.mpr hLandingDepth
      cases hs : s 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
        exact fun hp => hh.trans (h hp))
    hStrict hMargin hWidth (hLand 0 (by decide)).1
  have hFL (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hApF j).2
  have hY : f 1 + w 0 ≤ L 1 := by
    have h := (hOffsets 1).2.2
    change f 1 + w 0 + (fat + slack) ≤ L 1 at h
    omega
  have hZ' : f 2 + w 1 ≤ L 2 := by
    have h := (hOffsets 2).2.2
    change f 2 + w 1 + (fat + slack) ≤ L 2 at h
    omega
  have hExact := X.startingNativeExterior_eq_sdiff lo hi wing z fat w u
    (hAp.trans_le hFT) (hA.trans hFT) (hA.trans hPad) (hA.trans (hF 1).1)
    (by have h := (hApF 0).2; omega) hFL hLo (fun j => by have h := hHi j; omega)
    (by have h := Int.ofNat_le.mpr (hFL 2); omega) hY hZ'
    (hSafe.mono_right Set.subset_union_left)
  have hFarDepth : if s 2 then (landingDepth : ℤ) ≤ plane - R.lower 2 else
      (landingDepth : ℤ) ≤ R.upper 2 - plane := by
    cases hs : s 2 <;> simp [R, plane, openCornerBox, physicalChartCut, hs] <;> omega
  exact ⟨lo, hi, z, w, u, hNest, hOut, hHiPhase, hLoPhase, hOuter, hPlane, hPL, hPU, hLo, hHi, hExactNear,
    hRWidth, hPaddedBudget, hLand, hBand, hRoom, hRoomDepth, hSafe, hFarDepth, hSame, hOffsets, hFree, hExact, hPositive⟩






end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_preparedStartingReceiver_bounded_with_padded_budget_three_p2mProof_859ce401513a := @ContinuousRectangleTilings.TwoAxisCondition.exists_preparedStartingReceiver_bounded_with_padded_budget_three_p2mProof_859ce401513a
