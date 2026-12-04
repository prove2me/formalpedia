-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_jointNativeOwnerReceivers_withStartingNear_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:12:02.424241+00:00
-- url     : https://prove2.me/submissions/0d8c1239-c99b-44a5-9e56-655e9f59f951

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
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_0a.hex_fa.Def_RectangleTilingsStartingNativeOwnerNode
import Definitions.hex_59.hex_d1.Def_RectangleTilingsOrdinaryNativeOwnerNode
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_de.hex_61.Def_RectangleTilingsActualStartingSlots
import Definitions.hex_82.hex_bf.Def_RectangleTilingsJointNativeOwnerReceivers
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_40.hex_b0.Def_RectangleTilingsCohortPhysicalPlacement
import Theorems.hex_6a.hex_02.Thm_ContinuousRectangleTilings_FixedApertureBentExit_startingNode_omissions_fit
import Theorems.hex_78.hex_34.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_preparedStartingReceiver_bounded_with_padded_budget_three
import Theorems.hex_ad.hex_dc.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_wideNativeBandNode_bounded_three

/-! Reassemble the actual globally selected native tracks by their physical owner. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)



/-- The one-owner blocked-room requirement in both receiver solvers is
contained in the actual globally chosen forbidden-label finset. -/
theorem oneOwner_blockedCohortMeshLabels_subset
    (F : ↥S → HalfOpenLatticeBox 3) (mesh : ℕ) (v : ↥S) (j : Fin 3) :
    blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F v) mesh j ⊆
      blockedCohortMeshLabels (Finset.univ : Finset ↥S) F mesh j := by
  intro x hx
  rw [blockedCohortMeshLabels] at hx ⊢
  obtain ⟨_, _, hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hx⟩

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Select a genuine ordinary Q receiver from the globally fixed literal native tracks. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags RectilinearNetworkSkeleton



theorem transportNativeOwnerExit_readback {I J V : Type} [Fintype J]
    {banned : Fin 3 → Finset ℤ} {T pad minSpan turnMargin extra : ℕ}
    {owner : I → V} {F : V → HalfOpenLatticeBox 3} {f L : V → Fin 3 → ℕ}
    {s : V → Fin 3 → Bool} {axis : I → Fin 3} {cut : I → ℤ}
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra
      (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t))
    {t : I} {v : V} (h : owner t = v) :
    let Y := transportNativeOwnerExit X h
    Y.far = (X t).far ∧ Y.native.span = (X t).native.span ∧ Y.turn = (X t).turn := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- The ordinary native F/G node is obtained on the actual physical
owner fibre. It retains the globally protected tracks and can fill its
own exact projected complement into a later-selected common cell. -/
theorem TwoAxisCondition.exists_ordinaryNativeOwnerNode_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ B ∈ Q, ∀ j, (B j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K aperture clearance : ℕ, 2 ≤ aperture ∧ 0 < clearance ∧
      ∀ gap height : ℕ, clearance ≤ gap → a * M + gap ≤ height →
      ∀ {ι J : Type} [Fintype J]
        (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
        (F G : ↥S → HalfOpenLatticeBox 3) (f L : ↥S → Fin 3 → ℕ) (s : ↥S → Fin 3 → Bool)
        (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
        (cut : Slot S level len start top → ℤ),
      let I := Slot S level len start top
      let own := eventOwner S level len start top
      let dir := LiteralCohortTags.axis S level len start top
      ∀ (X : ∀ t : I, FixedApertureBentExit J banned T pad minSpan turnMargin extra
          (F (own t)) (f (own t)) (L (own t)) (s (own t)) (dir t) (cut t))
        (coarse : I → Site 3) (enlargement landingDepth outerDepth margin : ℕ) (v : ↥S),
      let Iv := ↥(nativeNodeSlots S level len start top v)
      let Y (t : Iv) := transportNativeOwnerExit X ((mem_nativeNodeSlots S level len start top).mp t.property)
      let mode := eventMode S level len start top v.val
      let anchor := openCornerAnchor (F v) (s v)
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      let travel := extra + 4 * T + landingDepth
      let required := ((((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)
      aperture ≤ T → aperture ≤ pad → 0 < minSpan → 0 < turnMargin →
      (∀ j, aperture ≤ f v j ∧ f v j + aperture ≤ L v j) →
      (∀ j, (F v).upper j - (F v).lower j = (f v j : ℤ)) →
      (∀ t : Iv, aperture ≤ (X t.val).native.span) →
      (∀ t : Iv, let r := (openCornerReach (f v) (L v) (openCornerTurnAxis (dir t.val)) : ℤ)
        r + (aperture : ℤ) ≤ cut t.val ∧ cut t.val + (X t.val).turn + 3 * (T : ℤ) ≤ r + extra) →
      (∀ (t : Iv) j, j ≠ (2 : Fin 3) → let r := (openCornerReach (f v) (L v) j : ℤ)
        let z := if j = dir t.val then r + ((X t.val).native.span : ℤ) else cut t.val + ((X t.val).turn : ℤ)
        r + (aperture : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + aperture ≤ r + extra) →
      (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) →
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset ↥S) F T j ⊆ banned j) →
      required < (margin : ℤ) → a * M + gap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      (∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach (f v) (L v) j : ℤ) + aperture) →
      (∀ j, openCornerAmbientLo anchor (s v) (G v) j = 0 ∨
        openCornerAmbientLo anchor (s v) (G v) j ≤ -(aperture : ℤ) - (mesh : ℤ)) →
      (∀ j, (openCornerReach (f v) (L v) j : ℤ) + travel + (aperture : ℤ) + mesh +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor (s v) (G v) j) →
      ∃ lo hi : Site 3, ∃ z : ℤ,
        let R := openCornerBox anchor (s v) lo hi
        let plane := physicalChartCut anchor (s v) 2 z
        let path (t : Iv) := (Y t).nativePathCore R wing plane
        let land (t : Iv) := nativeLandingRoom R T wing (Y t).far (s v 2) plane
        let terminals := mode.nativeTerminals anchor (s v) (f v) (L v)
        let before := nativeBeforeLanding R (s v 2) plane
        let old : Set (Site 3) := (mode.nativeObstacle anchor (s v) (f v) (L v) : Set (Site 3)) ∪
          {x | ∃ t, x ∈ (Y t).native.bentTrackCells (Y t).far (openCornerTurnAxis (dir t.val))}
        R.IsNestedIn (G v) ∧ (nativeFarReceiver R (s v 2) outerDepth).IsNestedIn (G v) ∧
        (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor (s v) j (hi j)) ∧
        (∀ j, lo j = openCornerAmbientLo anchor (s v) (G v) j ∨
          (mesh : ℤ) ∣ physicalChartCut anchor (s v) j (lo j)) ∧
        (∀ j, lo j ≤ 0) ∧ (∀ j, (openCornerReach (f v) (L v) j : ℤ) + aperture ≤ hi j) ∧
        (∀ j, R.upper j - R.lower j ≤ (openCornerReach (f v) (L v) j : ℤ) + travel + 2 * (aperture : ℤ) + 2 * mesh) ∧
        (T : ℤ) ∣ plane ∧ R.lower 2 < plane ∧ plane < R.upper 2 ∧
        (landingDepth : ℤ) + T ≤ (if s v 2 then plane - R.lower 2 else R.upper 2 - plane) ∧
        (∀ x ∈ old, if s v 2 then plane + 1 ≤ x 2 else x 2 + 1 < plane) ∧
        (∀ t, (T : ℤ) ≤ (nativeDeliveryEnd before T (Y t).far (s v 2)).2 -
          (nativeDeliveryEnd before T (Y t).far (s v 2)).1) ∧
        (∀ t, Disjoint (nativeDeliveryCollar before T (Y t).far (s v 2)).cells old) ∧
        (∀ (t : Iv) j, j ≠ (2 : Fin 3) → R.lower j ≤ (placedGridRoom mesh (coarse t.val)).lower j ∧
          (placedGridRoom mesh (coarse t.val)).upper j ≤ R.upper j) ∧
        (∀ t, (land t).IsNestedIn R ∧ path t ⊆ R.finsetCells ∧ Disjoint terminals (path t)) ∧
        (Pairwise fun t u => Disjoint (path t) (path u)) ∧ terminals ⊆ R.finsetCells ∧
        ∃ N : ProjectedReceiverSite Q M a K gap height R (terminals ∪ Finset.univ.biUnion path),
          N.axis = 2 ∧ N.side = s v 2 ∧ N.required = required := by
  classical
  obtain ⟨D, hD, solve⟩ := hQ.exists_wideNativeBandNode_bounded_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, aperture, clearance, hAp, hClr, solve⟩ := solve a ha hPhase
  refine ⟨K, aperture, clearance, hAp, hClr, ?_⟩
  intro gap height hGap hHeight ι J _ S level len start top F G f L s banned T pad minSpan turnMargin extra cut
    I own dir X coarse enlargement landingDepth outerDepth margin v Iv Y mode anchor wing mesh travel required
    hAT hAP hMinS hTurnP hFL hSize hSpan hTurn hLocal hLabel hInject hBanned hOverlap hHeightL hLM hMM hRes hNear hHigh
  obtain ⟨hMode, hDir, hCards⟩ := nativeNodeSlots_modes S level len start top v
  have hY (t : Iv) := transportNativeOwnerExit_readback X ((mem_nativeNodeSlots S level len start top).mp t.property)
  have hFar (t : Iv) : (Y t).far = (X t.val).far := (hY t).1
  have hSp (t : Iv) : (Y t).native.span = (X t.val).native.span := (hY t).2.1
  have hTr (t : Iv) : (Y t).turn = (X t.val).turn := (hY t).2.2
  have hMargin : 0 < margin := by
    have h : 0 ≤ required := Int.natCast_nonneg _
    omega
  have hBlocked (j : Fin 3) : blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F v) T j ⊆ banned j :=
    (oneOwner_blockedCohortMeshLabels_subset S F T v j).trans (hBanned j)
  obtain ⟨lo, hi, z, hNest, hOut, hHiPhase, hLoPhase, hRoom, _, hPlane, hPL, hPU, hLo, hHi, _,
    hWidth, hDep, hOld, _, hColDep, hSafe, hLand, hPath, hPair, hSep, hTerm, hFree, hExact, hFill⟩ :=
    solve gap height hGap hHeight mode (F v) (G v) (f v) (L v) (s v) (fun t : Iv => dir t.val)
      (fun t => cut t.val) Y (fun t => coarse t.val) enlargement landingDepth outerDepth margin
      hCards hAT hAP hMinS hTurnP hFL hSize hMode hDir
      (fun t => by simpa only [hSp] using hSpan t)
      (fun t => by simpa only [hTr] using hTurn t)
      (fun t j hj => by simpa only [hTr, hSp] using hLocal t j hj)
      (fun t j hj => by simpa only [hFar] using hLabel t.val j hj)
      (fun j hj t u he => Subtype.ext ((hInject j hj) he)) hBlocked hMargin hHeightL hLM hMM hRes hNear hHigh
  refine ⟨lo, hi, z, hNest, hOut, hHiPhase, hLoPhase, hLo, hHi, hWidth, hPlane, hPL, hPU,
    hDep, hOld, hColDep, hSafe, hRoom, fun t => ⟨hLand t, hPath t, hSep t⟩, hPair, hTerm, ?_⟩
  let R := openCornerBox anchor (s v) lo hi
  let free := nativeFreeCornerWindow R (s v 2) margin
  refine ⟨⟨2, s v 2, free, required, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro j hj
    have h := hFree j hj
    change free.lower j = R.lower j ∧ free.upper j = R.lower j + (margin : ℤ) at h
    exact ⟨h.1, by rw [h.1, h.2]; omega⟩
  · intro receiver hr
    obtain ⟨Z, hA, hS, hH, hT, hPositive, _⟩ := hFill receiver hr
    exact ⟨Z, hA, hS, hH, hT, by rw [← hExact]; exact hPositive⟩

end ContinuousRectangleTilings

end

/-! Select the literal direct collar and Q outlet on an actual starting-parked owner. -/
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags RectilinearNetworkSkeleton



theorem FixedApertureBentExit.reindexAxis_readback
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3}
    {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis axis' : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (h : axis = axis') :
    (X.reindexAxis h).far = X.far ∧ (X.reindexAxis h).native.span = X.native.span ∧
      (X.reindexAxis h).turn = X.turn := by cases h; exact ⟨rfl, rfl, rfl⟩

/-- The exact G continuation of a starting-parked native node is
read directly from its selected global track. Its genuine local
Q receiver omits the protected direct collar and the trimmed G path. -/
theorem TwoAxisCondition.exists_startingNativeOwnerNode_with_padded_budget_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ B ∈ Q, ∀ j, (B j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum periodicFat : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap height : ℕ, clearance ≤ gap → a * M + gap ≤ height →
      ∀ {ι J : Type} [Fintype J]
        (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
        (F G : ↥S → HalfOpenLatticeBox 3) (f L : ↥S → Fin 3 → ℕ) (s : ↥S → Fin 3 → Bool)
        (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
        (cut : Slot S level len start top → ℤ),
      let I := Slot S level len start top
      let own := eventOwner S level len start top
      let dir := LiteralCohortTags.axis S level len start top
      ∀ (X : ∀ t : I, FixedApertureBentExit J banned T pad minSpan turnMargin extra
          (F (own t)) (f (own t)) (L (own t)) (s (own t)) (dir t) (cut t))
        (coarse : I → Site 3) (enlargement aperture landingDepth outerDepth margin : ℕ)
        (need : Fin 3 → ℕ) (slack : ℕ) (i : ↥(startingCollarSlots S level len start top)),
      let t := i.val
      let v := own t
      let Y := (X t).reindexAxis (startingSlot_axis S level len start top i)
      let anchor := openCornerAnchor (F v) (s v)
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      let travel := extra + 4 * T + landingDepth
      let required := ((((22 * 22) ^ 3 + 27) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)
      fat ≤ aperture → aperture ≤ T → aperture ≤ pad → 0 < turnMargin →
      (∀ j, aperture ≤ f v j ∧ periodicFat ≤ f v j ∧ periodicFat ≤ need j) →
      (∀ j, f v j + need j + endpointAvoidanceWidth 24 M fat + (aperture + slack) ≤ L v j) →
      (∀ j, (F v).upper j - (F v).lower j = (f v j : ℤ)) →
      aperture ≤ (X t).native.span →
      ((openCornerReach (f v) (L v) 0 : ℤ) + (aperture : ℤ) ≤ cut t ∧
        cut t + (X t).turn + 3 * (T : ℤ) ≤ (openCornerReach (f v) (L v) 0 : ℤ) + extra) →
      (∀ j ≠ (2 : Fin 3), let r := (openCornerReach (f v) (L v) j : ℤ)
        let z := if j = (1 : Fin 3) then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
        r + (aperture : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + aperture ≤ r + extra) →
      (∀ j ≠ (2 : Fin 3), (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset ↥S) F T j ⊆ banned j) →
      required < (margin : ℤ) → a * M + gap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      (∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach (f v) (L v) j : ℤ) + aperture) →
      (∀ j, openCornerAmbientLo anchor (s v) (G v) j = 0 ∨
        openCornerAmbientLo anchor (s v) (G v) j ≤ -(aperture : ℤ) - (mesh : ℤ)) →
      (∀ j, (openCornerReach (f v) (L v) j : ℤ) + travel + (aperture : ℤ) + mesh +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi anchor (s v) (G v) j) →
      ∃ lo hi : Site 3, ∃ z : ℤ, ∃ w u : Fin 2 → ℕ,
        let R := openCornerBox anchor (s v) lo hi
        let plane := physicalChartCut anchor (s v) 2 z
        let C : StartingColumnCollar := ⟨anchor, s v, f v, L v, w, u⟩
        let before := nativeBeforeLanding R (s v 2) plane
        let land := nativeLandingRoom R T wing Y.far (s v 2) plane
        let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor (s v) (f v) (L v) : Set (Site 3)) ∪
          (Y.native.bentTrackCells Y.far 0 : Set (Site 3))
        let occupied := (C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG) ∪ Y.nativePathCore R wing plane
        let widths (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
        R.IsNestedIn (G v) ∧ (nativeFarReceiver R (s v 2) outerDepth).IsNestedIn (G v) ∧
        (∀ j, (mesh : ℤ) ∣ physicalChartCut anchor (s v) j (hi j)) ∧
        (∀ j, lo j = openCornerAmbientLo anchor (s v) (G v) j ∨ (mesh : ℤ) ∣ physicalChartCut anchor (s v) j (lo j)) ∧
        (∀ j, lo j ≤ 0) ∧ (∀ j, (openCornerReach (f v) (L v) j : ℤ) + 1 ≤ hi j) ∧
        (∀ j, (lo j = 0 ∧ openCornerAmbientLo anchor (s v) (G v) j = 0) ∨ lo j + (aperture : ℤ) ≤ 0) ∧
        (∀ j, R.upper j - R.lower j ≤ (openCornerReach (f v) (L v) j : ℤ) + travel + 2 * (aperture : ℤ) + 2 * mesh) ∧
        (∀ j, (openCornerReach (f v) (L v) j : ℤ) + (travel : ℤ) + (aperture : ℤ) ≤ hi j) ∧
        (T : ℤ) ∣ plane ∧ R.lower 2 < plane ∧ plane < R.upper 2 ∧
        (if s v 2 then (landingDepth : ℤ) ≤ plane - R.lower 2 else (landingDepth : ℤ) ≤ R.upper 2 - plane) ∧
        (∀ x ∈ old, if s v 2 then plane + 1 ≤ x 2 else x 2 + 1 < plane) ∧
        (placedGridRoom T Y.far).IsNestedIn before ∧
        (T : ℤ) ≤ (nativeDeliveryEnd before T Y.far (s v 2)).2 - (nativeDeliveryEnd before T Y.far (s v 2)).1 ∧
        Disjoint (nativeDeliveryCollar before T Y.far (s v 2)).cells old ∧
        (∀ j ≠ (2 : Fin 3), R.lower j ≤ (placedGridRoom mesh (coarse t)).lower j ∧
          (placedGridRoom mesh (coarse t)).upper j ≤ R.upper j) ∧
        (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ land.lower j ∧ land.upper j + (margin : ℤ) ≤ R.upper j) ∧
        u 0 = u 1 ∧ (∀ j, need j ≤ widths j ∧ (M : ℕ) ∣ widths j ∧ f v j + widths j + (fat + slack) ≤ L v j) ∧
        ∃ N : ProjectedReceiverSite Q M a K gap height R occupied,
          N.axis = 2 ∧ N.side = s v 2 ∧ N.required = required := by
  obtain ⟨D, hD, solve⟩ := hQ.exists_preparedStartingReceiver_bounded_with_padded_budget_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, periodicFat, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, periodicFat, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClr, solve⟩ := solve a ha hPhase
  refine ⟨K, fat, clear, hFat, hClr, ?_⟩
  intro gap height hGap hHeight ι J _ S level len start top F G f L s banned T pad minSpan turnMargin extra cut
    I own dir X coarse enlargement aperture landingDepth outerDepth margin need slack i t v Y anchor wing mesh travel required
    hFA hAT hAP hTurnP hFL hReserve hSize hSpan hTurn hLocal hLabel hBanned hOverlap hHeightL hLM hMM hRes hNear hHigh
  obtain ⟨hYFar, hYSpan, hYTurn⟩ := (X t).reindexAxis_readback (startingSlot_axis S level len start top i)
  change Y.far = (X t).far at hYFar
  change Y.native.span = (X t).native.span at hYSpan
  change Y.turn = (X t).turn at hYTurn
  have hMargin : 0 < margin := by
    have h : 0 ≤ required := Int.natCast_nonneg _
    omega
  have hBlocked (j : Fin 3) : blockedCohortMeshLabels (Finset.univ : Finset Unit) (fun _ => F v) T j ⊆ banned j :=
    (oneOwner_blockedCohortMeshLabels_subset S F T v j).trans (hBanned j)
  obtain ⟨lo, hi, z, w, u, hNest, hOut, hHiPhase, hLoPhase, hRoom, hPlane, hPL, hPU, hLo, hHi, hExactNear,
    hWidth, hPaddedBudget, hLand, hOld, hPlaced, hColDep, hSafe, hDep, hSame, hOffsets, hFree, hExact, hFill⟩ :=
    solve gap height hGap hHeight Y (G v) (coarse t) enlargement aperture landingDepth outerDepth margin need slack
      hFA hAT hAP hTurnP hFL hReserve hSize (by simpa only [hYSpan] using hSpan) (by simpa only [hYTurn] using hTurn)
      (fun j hj => by simpa only [hYFar] using hLabel j hj) hBlocked hMargin hHeightL hLM hMM hRes
      (fun j hj => by simpa only [hYSpan, hYTurn] using hLocal j hj) hNear hHigh
  refine ⟨lo, hi, z, w, u, hNest, hOut, hHiPhase, hLoPhase, hLo, hHi, hExactNear, hWidth, hPaddedBudget, hPlane, hPL, hPU,
    hDep, hOld, hPlaced, hColDep, hSafe, hRoom, hLand, hSame, hOffsets, ?_⟩
  let R := openCornerBox anchor (s v) lo hi
  let free := nativeFreeCornerWindow R (s v 2) margin
  refine ⟨⟨2, s v 2, free, required, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro j hj
    have h := hFree j hj
    change free.lower j = R.lower j ∧ free.upper j = R.lower j + (margin : ℤ) at h
    exact ⟨h.1, by rw [h.1, h.2]; omega⟩
  · intro receiver hr
    obtain ⟨Z, hA, hS, hH, hT, hPositive, _⟩ := hFill receiver hr
    exact ⟨Z, hA, hS, hH, hT, by rw [← hExact]; exact hPositive⟩




end ContinuousRectangleTilings

end

/-! Read the literal original footprint and periodic carrier from each actual native enclosure. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags

theorem existsUnique_startingCollarSlot_of_owner {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (v : ↥S) (hMode : eventMode S level len start top v.val = .startingParked) :
    ∃! t : ↥(startingCollarSlots S level len start top), eventOwner S level len start top t.val = v := by
  have hExit : (eventMode S level len start top v.val).hasExit 1 := by
    simp [hMode, OpenCornerExteriorMode.hasExit]
  obtain ⟨hOn, _, _⟩ := nativeNodeSlots_modes S level len start top v
  obtain ⟨t, ht⟩ := (hOn 1).mp hExit
  have hOwn : eventOwner S level len start top t.val = v :=
    (mem_nativeNodeSlots S level len start top).mp t.property
  have hStart : t.val.val.2 = false := by
    cases he : t.val.val.2
    · rfl
    · simp [LiteralCohortTags.axis, he] at ht
  have hVal : t.val.val.1 = v.val := congrArg Subtype.val hOwn
  let i : ↥(startingCollarSlots S level len start top) := ⟨t.val, (mem_startingCollarSlots S level len start top).mpr
    ⟨hStart, hVal ▸ hMode⟩⟩
  refine ⟨i, hOwn, ?_⟩
  intro j hj
  apply Subtype.ext
  exact eventOwner_axis_injective S level len start top j.val i.val (hj.trans hOwn.symm)
    ((startingSlot_axis S level len start top j).trans (startingSlot_axis S level len start top i).symm)





end ContinuousRectangleTilings

end

/-! Choose one compatible family of actual ordinary and starting native outlets. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 20000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags RectilinearNetworkSkeleton



namespace NativeOwnerReceiver

variable {Q : Finset (Box 3)} {M a K N gap height T mesh outerDepth : ℕ}
  {anchor : Site 3} {side : Fin 3 → Bool} {guard : HalfOpenLatticeBox 3}





end NativeOwnerReceiver

private theorem transportOwnerExit_path {I J V : Type} [Fintype J]
    {banned : Fin 3 → Finset ℤ} {T pad minSpan turnMargin extra : ℕ}
    {owner : I → V} {F : V → HalfOpenLatticeBox 3} {f L : V → Fin 3 → ℕ}
    {s : V → Fin 3 → Bool} {axis : I → Fin 3} {cut : I → ℤ}
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra
      (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t))
    {t : I} {v : V} (h : owner t = v) (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) :
    (transportNativeOwnerExit X h).nativePathCore R wing plane = (X t).nativePathCore R wing plane := by
  cases h
  rfl

private theorem reindexAxis_path {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3}
    {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis axis' : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (h : axis = axis') (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) :
    (X.reindexAxis h).nativePathCore R wing plane = X.nativePathCore R wing plane := by
  cases h
  rfl

private theorem reindexAxis_bentTrackCells {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3}
    {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis axis' : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut) (h : axis = axis') :
    (X.reindexAxis h).native.bentTrackCells (X.reindexAxis h).far (openCornerTurnAxis axis') =
      X.native.bentTrackCells X.far (openCornerTurnAxis axis) := by
  cases h
  rfl

/-- Both native branches share a period, an array scale, and packet-count and clearance
bounds. The count and aperture precede the later rounded guard dimensions.
The selected receiver at a starting owner uses the same literal collar returned to the
direct compiler and the same chosen track as its G continuation. -/
theorem TwoAxisCondition.exists_jointNativeOwnerReceivers_withStartingNear_three_p2mProof_23683996e6ec
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ B ∈ Q, ∀ j, (B j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum periodicFat : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K nativeAperture clearance : ℕ, 2 ≤ nativeAperture ∧ 0 < clearance ∧
      ∀ gap height : ℕ, clearance ≤ gap → a * M + gap ≤ height →
      ∀ {ι J : Type} [Fintype J]
        (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
        (F G : ↥S → HalfOpenLatticeBox 3) (f L : ↥S → Fin 3 → ℕ) (s : ↥S → Fin 3 → Bool)
        (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
        (cut : Slot S level len start top → ℤ),
      let I := Slot S level len start top
      let D := ↥(startingCollarSlots S level len start top)
      let own := eventOwner S level len start top
      let dir := LiteralCohortTags.axis S level len start top
      let mode (v : ↥S) := eventMode S level len start top v.val
      let anchor (v : ↥S) := openCornerAnchor (F v) (s v)
      ∀ (X : ∀ t : I, FixedApertureBentExit J banned T pad minSpan turnMargin extra
        (F (own t)) (f (own t)) (L (own t)) (s (own t)) (dir t) (cut t))
        (coarse : I → Site 3) (enlargement aperture landingDepth outerDepth margin : ℕ)
        (need : Fin 3 → ℕ) (slack : ℕ),
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      let travel := extra + 4 * T + landingDepth
      let required := ((((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)
      let slots (v : ↥S) := ↥(nativeNodeSlots S level len start top v)
      let Y (v : ↥S) (t : slots v) := transportNativeOwnerExit X
        ((mem_nativeNodeSlots S level len start top).mp t.property)
      let old (v : ↥S) := ((mode v).nativeObstacle (anchor v) (s v) (f v) (L v) : Set (Site 3)) ∪
        {x | ∃ t : slots v, x ∈ (Y v t).native.bentTrackCells (Y v t).far (openCornerTurnAxis (dir t.val))}
      let ready (v : ↥S) (N : NativeOwnerReceiver Q M a K gap height T mesh outerDepth (anchor v) (s v) (G v)) :=
        let before := nativeBeforeLanding N.box (s v 2) N.cut
        (∀ x ∈ old v, if s v 2 then N.cut + 1 ≤ x 2 else x 2 + 1 < N.cut) ∧
        (∀ t : slots v, (T : ℤ) ≤ (nativeDeliveryEnd before T (Y v t).far (s v 2)).2 -
          (nativeDeliveryEnd before T (Y v t).far (s v 2)).1) ∧
        ∀ t : slots v, Disjoint (nativeDeliveryCollar before T (Y v t).far (s v 2)).cells (old v)
      nativeAperture ≤ aperture → aperture ≤ T → aperture ≤ pad → 0 < minSpan → 0 < turnMargin →
      (∀ v j, aperture ≤ f v j ∧ f v j + aperture ≤ L v j) →
      (∀ v j, (F v).upper j - (F v).lower j = (f v j : ℤ)) →
      (∀ t, aperture ≤ (X t).native.span) →
      (∀ t, let v := own t
        let r := (openCornerReach (f v) (L v) (openCornerTurnAxis (dir t)) : ℤ)
        r + (aperture : ℤ) ≤ cut t ∧ cut t + (X t).turn + 3 * (T : ℤ) ≤ r + extra) →
      (∀ t j, j ≠ (2 : Fin 3) → let v := own t
        let r := (openCornerReach (f v) (L v) j : ℤ)
        let z := if j = dir t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
        r + (aperture : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + aperture ≤ r + extra) →
      (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) →
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset ↥S) F T j ⊆ banned j) →
      required < (margin : ℤ) → a * M + gap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      (∀ v, ∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach (f v) (L v) j : ℤ)) →
      (∀ v j, openCornerAmbientLo (anchor v) (s v) (G v) j = 0 ∨
        openCornerAmbientLo (anchor v) (s v) (G v) j ≤ -(aperture : ℤ) - (mesh : ℤ)) →
      (∀ v j, (openCornerReach (f v) (L v) j : ℤ) + travel + (aperture : ℤ) + mesh +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi (anchor v) (s v) (G v) j) →
      (∀ i : D, ∀ j, periodicFat ≤ f (own i.val) j ∧ periodicFat ≤ need j) →
      (∀ i : D, ∀ j, f (own i.val) j + need j + endpointAvoidanceWidth 24 M nativeAperture +
        (aperture + slack) ≤ L (own i.val) j) →
      ∃ (R : ∀ v, NativeOwnerReceiver Q M a K gap height T mesh outerDepth (anchor v) (s v) (G v))
        (C : D → StartingColumnCollar),
        let path (t : I) := (X t).nativePathCore (R (own t)).box wing (R (own t)).cut
        (∀ v, (R v).site.required ≤ required) ∧
        (∀ v j, (openCornerReach (f v) (L v) j : ℤ) + 1 ≤ (R v).hi j) ∧
        (∀ v j, (R v).box.upper j - (R v).box.lower j ≤
          (openCornerReach (f v) (L v) j : ℤ) + travel + 2 * (aperture : ℤ) + 2 * mesh) ∧
        (∀ v, if s v 2 then (landingDepth : ℤ) ≤ (R v).cut - (R v).box.lower 2
          else (landingDepth : ℤ) ≤ (R v).box.upper 2 - (R v).cut) ∧
        (∀ v, ready v (R v)) ∧
        (∀ t j, j ≠ (2 : Fin 3) → (R (own t)).box.lower j ≤ (placedGridRoom mesh (coarse t)).lower j ∧
          (placedGridRoom mesh (coarse t)).upper j ≤ (R (own t)).box.upper j) ∧
        (∀ v, mode v ≠ .startingParked → (R v).omitted =
          (mode v).nativeTerminals (anchor v) (s v) (f v) (L v) ∪
          (nativeNodeSlots S level len start top v).biUnion path) ∧
        (∀ i, let v := own i.val
          (R v).omitted = ((C i).original.footprint.finsetCells ∪ (C i).directBase ∪ (C i).remainingG) ∪ path i.val) ∧
        (∀ i, let v := own i.val
          C i = ⟨anchor v, s v, f v, L v, (C i).collarWidth, (C i).extensionWidth⟩) ∧
        (∀ i, (C i).extensionWidth 0 = (C i).extensionWidth 1) ∧
        (∀ i j, let w := (![(C i).extensionWidth 0, (C i).collarWidth 0, (C i).collarWidth 1] : Fin 3 → ℕ) j
          need j ≤ w ∧ (M : ℕ) ∣ w ∧ f (own i.val) j + w + slack ≤ L (own i.val) j) ∧
        (∀ (i : D) j, let v := own i.val
          (((R v).lo j = 0 ∧ openCornerAmbientLo (anchor v) (s v) (G v) j = 0) ∨
            (R v).lo j + (aperture : ℤ) ≤ 0)) ∧
        (∀ v, mode v ≠ .startingParked →
          (∀ t : slots v, path t.val ⊆ (R v).box.finsetCells ∧
            Disjoint ((mode v).nativeTerminals (anchor v) (s v) (f v) (L v)) (path t.val)) ∧
          (Pairwise fun t u : slots v => Disjoint (path t.val) (path u.val)) ∧
          (mode v).nativeTerminals (anchor v) (s v) (f v) (L v) ⊆ (R v).box.finsetCells) ∧
        (∀ i : D, let v := own i.val
          wing ≤ (X i.val).native.span →
          (R v).omitted ⊆ (R v).box.finsetCells ∧
          Disjoint ((C i).original.footprint.finsetCells ∪ (C i).directBase ∪ (C i).remainingG) (path i.val)) := by
  classical
  obtain ⟨Do, hDo, ordinary⟩ := hQ.exists_ordinaryNativeOwnerNode_three
  obtain ⟨Ds, _, starting⟩ := hQ.exists_startingNativeOwnerNode_with_padded_budget_three
  refine ⟨max Do Ds, hDo.trans_le (le_max_left _ _), fun M hM hD => ?_⟩
  obtain ⟨mo, hmo, ordinary⟩ := ordinary M hM ((le_max_left _ _).trans hD)
  obtain ⟨ms, periodicFat, _, starting⟩ := starting M hM ((le_max_right _ _).trans hD)
  refine ⟨max mo ms, periodicFat, hmo.trans_le (le_max_left _ _), fun a ha hPhase => ?_⟩
  obtain ⟨Ko, Ao, Co, hAo, hCo, ordinary⟩ := ordinary a ((le_max_left _ _).trans ha) hPhase
  obtain ⟨Ks, As, Cs, _, _, starting⟩ := starting a ((le_max_right _ _).trans ha) hPhase
  let K := max Ko Ks
  let apertureFloor := max Ao As
  refine ⟨K, apertureFloor, max Co Cs, hAo.trans (le_max_left _ _), hCo.trans_le (le_max_left _ _), ?_⟩
  intro gap height hGap hHeight ι J _ S level len start top F G f L s banned T pad minSpan turnMargin extra cut
    I D own dir mode anchor X coarse enlargement aperture landingDepth outerDepth margin need slack wing mesh travel required slots Y old ready
    hAp hT hPad hMin hTurn hSize hF hSpan hCut hLocal hLabels hInject hBanned hRequired hDepth hMargin hMesh hReach hLo hHi
    hStartMin hStartReserve
  have hAo' : Ao ≤ aperture := (le_max_left _ _).trans hAp
  have hAs' : As ≤ aperture := (le_max_right _ _).trans hAp
  have hMono {K₁ : ℕ} (h : K₁ ≤ K) : projectedOutletWindowWidth M a K₁ gap ≤ projectedOutletWindowWidth M a K gap := by
    unfold projectedOutletWindowWidth
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have hReqO : ((((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M a Ko gap : ℕ) : ℤ) ≤ required :=
    Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (hMono (le_max_left _ _)))
  have hReqS : ((((22 * 22) ^ 3 + 27) * projectedOutletWindowWidth M a Ks gap : ℕ) : ℤ) ≤ required :=
    Int.ofNat_le.mpr (Nat.mul_le_mul (show (22 * 22 : ℕ) ^ (3 : ℕ) + 27 ≤ (32 * 32) ^ (3 : ℕ) + 54 by decide)
      (hMono (le_max_right _ _)))
  have ordinaryAt (v : ↥S) : ∃ N : NativeOwnerReceiver Q M a K gap height T mesh outerDepth (anchor v) (s v) (G v),
      N.site.required ≤ required ∧
      (∀ j, (openCornerReach (f v) (L v) j : ℤ) + 1 ≤ N.hi j) ∧
      (∀ j, N.box.upper j - N.box.lower j ≤
        (openCornerReach (f v) (L v) j : ℤ) + travel + 2 * (aperture : ℤ) + 2 * mesh) ∧
      (if s v 2 then (landingDepth : ℤ) ≤ N.cut - N.box.lower 2 else (landingDepth : ℤ) ≤ N.box.upper 2 - N.cut) ∧
      ready v N ∧
      (∀ (t : ↥(nativeNodeSlots S level len start top v)) j, j ≠ (2 : Fin 3) →
        N.box.lower j ≤ (placedGridRoom mesh (coarse t.val)).lower j ∧
        (placedGridRoom mesh (coarse t.val)).upper j ≤ N.box.upper j) ∧
      N.omitted = (mode v).nativeTerminals (anchor v) (s v) (f v) (L v) ∪
        (nativeNodeSlots S level len start top v).biUnion (fun t => (X t).nativePathCore N.box wing N.cut) ∧
      (∀ t : slots v, (X t.val).nativePathCore N.box wing N.cut ⊆ N.box.finsetCells ∧
        Disjoint ((mode v).nativeTerminals (anchor v) (s v) (f v) (L v)) ((X t.val).nativePathCore N.box wing N.cut)) ∧
      (Pairwise fun t u : slots v => Disjoint ((X t.val).nativePathCore N.box wing N.cut)
        ((X u.val).nativePathCore N.box wing N.cut)) ∧
      (mode v).nativeTerminals (anchor v) (s v) (f v) (L v) ⊆ N.box.finsetCells := by
    -- Construct the ordinary member on its original owner fibre.
    let Gv := nativeNodeSlots S level len start top v
    have ownEq (t : ↥Gv) : own t.val = v := (mem_nativeNodeSlots S level len start top).mp t.property
    have turnAt (t : ↥Gv) := hCut t.val
    have localAt (t : ↥Gv) := hLocal t.val
    obtain ⟨lo, hi, z, hNest, hFar, hUpper, hLower, hZero, hHigh, hWidth, hGrid, hCL, hCU,
      hLand, hOld, hDelivery, hCollar, hFit, hPathLocal, hPairLocal, hTerminal, N, hAxis, hSide, hReq⟩ :=
      ordinary gap height ((le_max_left _ _).trans hGap) hHeight S level len start top F G f L s
        banned T pad minSpan turnMargin extra cut X coarse enlargement landingDepth outerDepth margin v
        (hAo'.trans hT) (hAo'.trans hPad) hMin hTurn
        (fun j => ⟨hAo'.trans (hSize v j).1, (Nat.add_le_add_left hAo' _).trans (hSize v j).2⟩)
        (hF v) (fun t => hAo'.trans (hSpan t.val))
        (fun t => by
          have h := turnAt t
          dsimp only at h ⊢
          rw [congrArg (fun v => (openCornerReach (f v) (L v) (openCornerTurnAxis (dir t.val)) : ℤ)) (ownEq t)] at h
          exact ⟨(add_le_add_right (Int.ofNat_le.mpr hAo') _).trans h.1, h.2⟩)
        (fun t j hj => by
          have h := localAt t j hj
          dsimp only at h ⊢
          rw [congrArg (fun v => (openCornerReach (f v) (L v) j : ℤ)) (ownEq t)] at h
          have hp := Int.ofNat_le.mpr hAo'
          exact ⟨(add_le_add_left (add_le_add_right hp _) _).trans h.1,
            (add_le_add_right hp _).trans h.2⟩)
        hLabels hInject hBanned (hReqO.trans_lt hRequired) hDepth hMargin hMesh
        (fun j hj => by have h := hReach v j hj; omega)
        (fun j => (hLo v j).imp_right (fun h => by
          dsimp only [anchor, mesh] at h ⊢
          have hp := Int.ofNat_le.mpr hAo'
          omega))
        (fun j => by
          have h := hHi v j
          dsimp only [anchor, travel, mesh] at h ⊢
          have hp := Int.ofNat_le.mpr hAo'
          omega)
    let node : NativeOwnerReceiver Q M a Ko gap height T mesh outerDepth (anchor v) (s v) (G v) :=
      ⟨lo, hi, physicalChartCut (anchor v) (s v) 2 z, _, N, hAxis, hSide, hNest, hFar, hUpper, hLower, hZero,
        hGrid, hCL, hCU⟩
    refine ⟨node.widen (le_max_left _ _), hReq.trans_le hReqO, ?_, ?_, ?_, ⟨hOld, hDelivery, hCollar⟩, hFit, ?_, ?_, ?_, hTerminal⟩
    · intro j
      have h := hHigh j
      change (openCornerReach (f v) (L v) j : ℤ) + (Ao : ℤ) ≤ hi j at h
      have ha := Int.ofNat_le.mpr hAo
      change (openCornerReach (f v) (L v) j : ℤ) + 1 ≤ hi j
      omega
    · intro j
      have h := hWidth j
      have hp := Int.ofNat_le.mpr hAo'
      change (openCornerBox (anchor v) (s v) lo hi).upper j - (openCornerBox (anchor v) (s v) lo hi).lower j ≤ _
      exact h.trans (by dsimp only [travel, mesh]; omega)
    · change if s v 2 then (landingDepth : ℤ) ≤ node.cut - node.box.lower 2
        else (landingDepth : ℤ) ≤ node.box.upper 2 - node.cut
      change (landingDepth : ℤ) + T ≤ (if s v 2 then node.cut - node.box.lower 2 else node.box.upper 2 - node.cut) at hLand
      cases hs : s v 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hLand ⊢ <;> omega
    · let path (t : ↥Gv) := (transportNativeOwnerExit X (ownEq t)).nativePathCore node.box wing node.cut
      have hUnion : Finset.univ.biUnion path = Gv.biUnion (fun t => (X t).nativePathCore node.box wing node.cut) := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, ht⟩
          exact ⟨t.val, t.property, (transportOwnerExit_path X (ownEq t) node.box wing node.cut) ▸ ht⟩
        · rintro ⟨t, htv, ht⟩
          let u : ↥Gv := ⟨t, htv⟩
          refine ⟨u, ?_⟩
          change x ∈ (transportNativeOwnerExit X (ownEq u)).nativePathCore node.box wing node.cut
          rw [transportOwnerExit_path]
          exact ht
      exact congrArg ((mode v).nativeTerminals (anchor v) (s v) (f v) (L v) ∪ ·) hUnion
    · intro t
      let p := (transportNativeOwnerExit X (ownEq t)).nativePathCore node.box wing node.cut
      have h : p ⊆ node.box.finsetCells ∧
          Disjoint ((mode v).nativeTerminals (anchor v) (s v) (f v) (L v)) p := (hPathLocal t).2
      unfold p at h
      rwa [transportOwnerExit_path X (ownEq t) node.box wing node.cut] at h
    · intro t u hne
      have h : Disjoint ((transportNativeOwnerExit X (ownEq t)).nativePathCore node.box wing node.cut)
          ((transportNativeOwnerExit X (ownEq u)).nativePathCore node.box wing node.cut) := hPairLocal hne
      rwa [transportOwnerExit_path X (ownEq t) node.box wing node.cut,
        transportOwnerExit_path X (ownEq u) node.box wing node.cut] at h
  have startingAt (i : D) : let v := own i.val
    ∃ (N : NativeOwnerReceiver Q M a K gap height T mesh outerDepth (anchor v) (s v) (G v))
      (C : StartingColumnCollar),
      N.site.required ≤ required ∧
      (∀ j, (openCornerReach (f v) (L v) j : ℤ) + 1 ≤ N.hi j) ∧
      (∀ j, N.box.upper j - N.box.lower j ≤
        (openCornerReach (f v) (L v) j : ℤ) + travel + 2 * (aperture : ℤ) + 2 * mesh) ∧
      (if s v 2 then (landingDepth : ℤ) ≤ N.cut - N.box.lower 2 else (landingDepth : ℤ) ≤ N.box.upper 2 - N.cut) ∧
      ready v N ∧
      (∀ j, j ≠ (2 : Fin 3) → N.box.lower j ≤ (placedGridRoom mesh (coarse i.val)).lower j ∧
        (placedGridRoom mesh (coarse i.val)).upper j ≤ N.box.upper j) ∧
      N.omitted = (C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG) ∪
        (X i.val).nativePathCore N.box wing N.cut ∧
      C = ⟨anchor v, s v, f v, L v, C.collarWidth, C.extensionWidth⟩ ∧
      C.extensionWidth 0 = C.extensionWidth 1 ∧
      (∀ j, let w := (![C.extensionWidth 0, C.collarWidth 0, C.collarWidth 1] : Fin 3 → ℕ) j
        need j ≤ w ∧ (M : ℕ) ∣ w ∧ f v j + w + slack ≤ L v j) ∧
      (∀ j, (N.lo j = 0 ∧ openCornerAmbientLo (anchor v) (s v) (G v) j = 0) ∨
        N.lo j + (aperture : ℤ) ≤ 0) ∧
      (wing ≤ (X i.val).native.span → N.omitted ⊆ N.box.finsetCells ∧
        Disjoint (C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG)
          ((X i.val).nativePathCore N.box wing N.cut)) := by
    intro v
    have hDir : dir i.val = 1 := startingSlot_axis S level len start top i
    have hBudget (j : Fin 3) : f v j + need j + endpointAvoidanceWidth 24 M As + (aperture + slack) ≤ L v j := by
      have h := hStartReserve i j
      change f v j + need j + endpointAvoidanceWidth 24 M apertureFloor + (aperture + slack) ≤ L v j at h
      have he : endpointAvoidanceWidth 24 M As ≤ endpointAvoidanceWidth 24 M apertureFloor := by
        unfold endpointAvoidanceWidth
        gcongr
        exact le_max_right _ _
      omega
    obtain ⟨lo, hi, z, w, u, hNest, hFar, hUpper, hLower, hZero, hHigh, hNear, hWidth, hPadded, hGrid, hCL, hCU,
      hLand, hOld, hPlaced, hDelivery, hCollar, hFit, hLandFit, hSame, hSizes, N, hAxis, hSide, hReq⟩ :=
      starting gap height ((le_max_right _ _).trans hGap) hHeight S level len start top F G f L s
        banned T pad minSpan turnMargin extra cut X coarse enlargement aperture landingDepth outerDepth margin need slack i
        hAs' hT hPad hTurn (fun j => ⟨(hSize v j).1, (hStartMin i j).1, (hStartMin i j).2⟩)
        hBudget (hF v) (hSpan i.val)
        (by
          have h := hCut i.val
          dsimp only at h
          have he : openCornerTurnAxis (dir i.val) = 0 := by rw [hDir]; rfl
          rw [congrArg (fun j => (openCornerReach (f v) (L v) j : ℤ)) he] at h
          exact h)
        (fun j hj => by
          have h := hLocal i.val j hj
          dsimp only at h ⊢
          by_cases hJ : j = (1 : Fin 3)
          · have hJ' : j = dir i.val := hJ.trans hDir.symm
            simpa only [if_pos hJ, if_pos hJ'] using h
          · have hJ' : j ≠ dir i.val := fun e => hJ (e.trans hDir)
            simpa only [if_neg hJ, if_neg hJ'] using h)
        (hLabels i.val) hBanned (hReqS.trans_lt hRequired) hDepth hMargin hMesh
        (fun j hj => (hReach v j hj).trans (le_add_of_nonneg_right (Int.natCast_nonneg aperture))) (hLo v) (hHi v)
    let C : StartingColumnCollar := ⟨anchor v, s v, f v, L v, w, u⟩
    let node : NativeOwnerReceiver Q M a Ks gap height T mesh outerDepth (anchor v) (s v) (G v) :=
      ⟨lo, hi, physicalChartCut (anchor v) (s v) 2 z, _, N, hAxis, hSide, hNest, hFar, hUpper, hLower, hZero,
        hGrid, hCL, hCU⟩
    refine ⟨node.widen (le_max_right _ _), C, hReq.trans_le hReqS, hHigh, hWidth, hLand, ?_, hFit, ?_, rfl,
      hSame, ?_, hNear, ?_⟩
    · let t₀ : slots v := ⟨i.val, (mem_nativeNodeSlots S level len start top).mpr rfl⟩
      let X₀ := (X i.val).reindexAxis hDir
      have every (t : slots v) : t = t₀ := (startingSlot_nodeEquivUnit S level len start top i).injective (Subsingleton.elim _ _)
      have hMode : mode v = .startingParked := ((mem_startingCollarSlots S level len start top).mp i.property).2
      have hFar_eq : (Y v t₀).far = X₀.far := ((X i.val).reindexAxis_readback hDir).1.symm
      have hCells : (Y v t₀).native.bentTrackCells (Y v t₀).far (openCornerTurnAxis (dir t₀.val)) =
          X₀.native.bentTrackCells X₀.far 0 := (reindexAxis_bentTrackCells (X i.val) hDir).symm
      let old₀ : Set (Site 3) := (OpenCornerExteriorMode.startingParked.nativeObstacle (anchor v) (s v) (f v) (L v) : Set (Site 3)) ∪
        (X₀.native.bentTrackCells X₀.far 0 : Set (Site 3))
      have hOld_eq : old v = old₀ := by
        change ((mode v).nativeObstacle (anchor v) (s v) (f v) (L v) : Set (Site 3)) ∪
          {x | ∃ t : slots v, x ∈ (Y v t).native.bentTrackCells (Y v t).far (openCornerTurnAxis (dir t.val))} = old₀
        rw [hMode]
        refine congrArg ((OpenCornerExteriorMode.startingParked.nativeObstacle (anchor v) (s v) (f v) (L v) : Set (Site 3)) ∪ ·) ?_
        ext x
        change (∃ t : slots v, x ∈ (Y v t).native.bentTrackCells (Y v t).far (openCornerTurnAxis (dir t.val))) ↔
          x ∈ X₀.native.bentTrackCells X₀.far 0
        constructor
        · rintro ⟨t, ht⟩
          rwa [every t, hCells] at ht
        · intro hx
          exact ⟨t₀, by rwa [hCells]⟩
      change (∀ x ∈ old v, if s v 2 then node.cut + 1 ≤ x 2 else x 2 + 1 < node.cut) ∧ _
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        have hn : x ∈ old₀ := by rw [← hOld_eq]; exact hx
        exact hOld x hn
      · intro t
        rw [every t, hFar_eq]
        exact hDelivery
      · intro t
        rw [every t, hFar_eq, hOld_eq]
        exact hCollar
    · exact congrArg (((C.original.footprint.finsetCells ∪ C.directBase) ∪ C.remainingG) ∪ ·)
        (reindexAxis_path (X i.val) hDir node.box wing node.cut)
    · intro j
      have hj := hSizes j
      dsimp only at hj ⊢
      refine ⟨hj.1, hj.2.1, ?_⟩
      exact le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _) hj.2.2
    · intro hWing
      let E := (X i.val).reindexAxis hDir
      have hSpanE : E.native.span = (X i.val).native.span := ((X i.val).reindexAxis_readback hDir).2.1
      have hApPos : 0 < aperture := (show 0 < Ao by omega).trans_le hAo'
      have hTurnBudget := hCut i.val
      have hTurnAxis : openCornerTurnAxis (dir i.val) = 0 := by rw [hDir]; rfl
      dsimp only at hTurnBudget
      rw [congrArg (fun j => (openCornerReach (f v) (L v) j : ℤ)) hTurnAxis] at hTurnBudget
      have hHiPad (j : Fin 3) : (openCornerPaddedReach (f v) (L v) extra j : ℤ) ≤ hi j := by
        have h := hPadded j
        change (openCornerReach (f v) (L v) j : ℤ) + ((extra + 4 * T + landingDepth : ℕ) : ℤ) +
          (aperture : ℤ) ≤ hi j at h
        have ht : extra ≤ extra + 4 * T + landingDepth := by omega
        have ht' : (extra : ℤ) ≤ ((extra + 4 * T + landingDepth : ℕ) : ℤ) := Int.ofNat_le.mpr ht
        have hm : (openCornerReach (f v) (L v) j : ℤ) + (extra : ℤ) ≤
            (openCornerReach (f v) (L v) j : ℤ) + ((extra + 4 * T + landingDepth : ℕ) : ℤ) := by omega
        refine (show (openCornerPaddedReach (f v) (L v) extra j : ℤ) ≤
          (openCornerReach (f v) (L v) j : ℤ) + (extra : ℤ) from ?_).trans
          (hm.trans ((le_add_of_nonneg_right (Int.natCast_nonneg _)).trans h))
        exact_mod_cast Nat.add_le_add_left (show (if j = 2 then 0 else extra) ≤ extra by split <;> omega) _
      have hWidths (j : Fin 3) : f v j + (![u 0, w 0, w 1] : Fin 3 → ℕ) j ≤ L v j :=
        (Nat.le_add_right _ _).trans (hSizes j).2.2
      have hPath := E.startingNode_omissions_fit lo hi wing aperture node.cut w u
        (hApPos.trans_le hT) hTurn hPad hT (hSize v 1).1 (hSize v 0).2
        (fun j => (Nat.le_add_right _ _).trans (hSize v j).2)
        (hSpanE ▸ hApPos.trans_le (hSpan i.val)) (hSpanE ▸ hWing)
        (by have hf := Int.natCast_nonneg (openCornerReach (f v) (L v) 0); omega)
        (by rw [((X i.val).reindexAxis_readback hDir).2.2]; exact hTurnBudget.2)
        hZero hHiPad (hWidths 1) (hWidths 2) (hWidths 0) hSame hCL.le hCU.le hPlaced
        (fun j hj => by
          let cell := nativeLandingRoom node.box T wing E.far (s v 2) node.cut
          have he : node.box.lower j + (margin : ℤ) ≤ cell.lower j ∧
              cell.upper j + (margin : ℤ) ≤ node.box.upper j := hLandFit j hj
          change node.box.lower j ≤ cell.lower j ∧ cell.upper j ≤ node.box.upper j
          have hm := Int.natCast_nonneg margin
          exact ⟨by omega, by omega⟩)
      refine ⟨hPath.1, ?_⟩
      change Disjoint (C.original.footprint.finsetCells ∪ C.directBase ∪ C.remainingG)
        ((X i.val).nativePathCore node.box wing node.cut)
      rw [← reindexAxis_path (X i.val) hDir node.box wing node.cut]
      exact hPath.2
  choose O hORequired hOHi hOWidth hODepth hOReady hOFit hOOmitted hOPaths hOPair hOTerminal using ordinaryAt
  choose A C hARequired hAHi hAWidth hADepth hAReady hAFit hAOmitted hAC hASame hAWidths hANear hAGeom using startingAt
  let first (v : ↥S) (hv : mode v = .startingParked) : D :=
    (existsUnique_startingCollarSlot_of_owner S level len start top v hv).exists.choose
  have owner_first (v : ↥S) (hv : mode v = .startingParked) : own (first v hv).val = v :=
    (existsUnique_startingCollarSlot_of_owner S level len start top v hv).exists.choose_spec
  have mode_start (i : D) : mode (own i.val) = .startingParked :=
    ((mem_startingCollarSlots S level len start top).mp i.property).2
  have first_start (i : D) : first (own i.val) (mode_start i) = i := by
    exact (existsUnique_startingCollarSlot_of_owner S level len start top (own i.val) (mode_start i)).unique
      (owner_first (own i.val) (mode_start i)) (show own i.val = own i.val from rfl)
  let R (v : ↥S) : NativeOwnerReceiver Q M a K gap height T mesh outerDepth (anchor v) (s v) (G v) :=
    if hv : mode v = .startingParked then owner_first v hv ▸ A (first v hv) else O v
  have hRStart (i : D) : R (own i.val) = A i := by
    unfold R
    rw [dif_pos (mode_start i)]
    have transport_eq {j : D} (hj : j = i) (he : own j.val = own i.val) : (he ▸ A j) = A i := by
      subst j
      rfl
    exact transport_eq (first_start i) (owner_first (own i.val) (mode_start i))
  have hROrd (v : ↥S) (hv : mode v ≠ .startingParked) : R v = O v := dif_neg hv
  have nodeCases (P : ∀ v, NativeOwnerReceiver Q M a K gap height T mesh outerDepth (anchor v) (s v) (G v) → Prop)
      (hO : ∀ v, P v (O v)) (hA : ∀ i : D, P (own i.val) (A i)) (v : ↥S) : P v (R v) := by
    by_cases hv : mode v = .startingParked
    · obtain ⟨i, hi, _⟩ := existsUnique_startingCollarSlot_of_owner S level len start top v hv
      change own i.val = v at hi
      subst v
      rw [hRStart i]
      exact hA i
    · rw [hROrd v hv]
      exact hO v
  refine ⟨R, C, ?_, ?_, ?_, ?_, nodeCases ready hOReady hAReady, ?_, ?_, ?_, hAC, hASame, hAWidths, ?_, ?_, ?_⟩
  · exact nodeCases (fun _ N => N.site.required ≤ required) hORequired hARequired
  · exact nodeCases (fun v N => ∀ j, (openCornerReach (f v) (L v) j : ℤ) + 1 ≤ N.hi j) hOHi hAHi
  · exact nodeCases (fun v N => ∀ j, N.box.upper j - N.box.lower j ≤
      (openCornerReach (f v) (L v) j : ℤ) + travel + 2 * (aperture : ℤ) + 2 * mesh) hOWidth hAWidth
  · exact nodeCases (fun v N => if s v 2 then (landingDepth : ℤ) ≤ N.cut - N.box.lower 2
      else (landingDepth : ℤ) ≤ N.box.upper 2 - N.cut) hODepth hADepth
  · intro t j hj
    by_cases hv : mode (own t) = .startingParked
    · obtain ⟨i, hi, _⟩ := existsUnique_startingCollarSlot_of_owner S level len start top (own t) hv
      let b : ↥(nativeNodeSlots S level len start top (own i.val)) :=
        ⟨t, (mem_nativeNodeSlots S level len start top).mpr hi.symm⟩
      let c : ↥(nativeNodeSlots S level len start top (own i.val)) :=
        ⟨i.val, (mem_nativeNodeSlots S level len start top).mpr rfl⟩
      have he : b = c := (startingSlot_nodeEquivUnit S level len start top i).injective (Subsingleton.elim _ _)
      have ht : t = i.val := congrArg Subtype.val he
      subst t
      rw [hRStart i]
      exact hAFit i j hj
    · rw [hROrd (own t) hv]
      exact hOFit (own t) ⟨t, (mem_nativeNodeSlots S level len start top).mpr rfl⟩ j hj
  · intro v hv
    have eq (t : I) (ht : t ∈ nativeNodeSlots S level len start top v) :
        (X t).nativePathCore (R (own t)).box wing (R (own t)).cut =
          (X t).nativePathCore (O v).box wing (O v).cut := by
      have he : own t = v := (mem_nativeNodeSlots S level len start top).mp ht
      rw [congrArg (fun u => (R u).box) he, congrArg (fun u => (R u).cut) he, hROrd v hv]
    change (R v).omitted = (mode v).nativeTerminals (anchor v) (s v) (f v) (L v) ∪
      (nativeNodeSlots S level len start top v).biUnion (fun t => (X t).nativePathCore (R (own t)).box wing (R (own t)).cut)
    calc
      (R v).omitted = (O v).omitted := congrArg NativeOwnerReceiver.omitted (hROrd v hv)
      _ = _ := (hOOmitted v).trans (congrArg ((mode v).nativeTerminals (anchor v) (s v) (f v) (L v) ∪ ·)
        (Finset.biUnion_congr rfl fun t ht => (eq t ht).symm))
  · intro i
    dsimp only
    simpa only [hRStart] using hAOmitted i
  · intro i
    dsimp only
    rw [hRStart i]
    exact hANear i
  · intro v hv
    have fit (t : slots v) : (R (own t.val)).box = (O v).box ∧ (R (own t.val)).cut = (O v).cut := by
      have he : own t.val = v := (mem_nativeNodeSlots S level len start top).mp t.property
      refine ⟨?_, ?_⟩
      · rw [congrArg (fun u => (R u).box) he, hROrd v hv]
      · rw [congrArg (fun u => (R u).cut) he, hROrd v hv]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro t
      rw [(fit t).1, (fit t).2, hROrd v hv]
      exact hOPaths v t
    · intro t u hne
      rw [(fit t).1, (fit t).2, (fit u).1, (fit u).2]
      exact hOPair v hne
    · simpa only [hROrd v hv] using hOTerminal v
  · intro i
    dsimp only
    rw [hRStart i]
    exact hAGeom i



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_jointNativeOwnerReceivers_withStartingNear_three_p2mProof_23683996e6ec := @ContinuousRectangleTilings.TwoAxisCondition.exists_jointNativeOwnerReceivers_withStartingNear_three_p2mProof_23683996e6ec
