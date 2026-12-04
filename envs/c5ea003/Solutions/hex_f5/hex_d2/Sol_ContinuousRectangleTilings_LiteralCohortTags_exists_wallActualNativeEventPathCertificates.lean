-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_wallActualNativeEventPathCertificates
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:14:29.354345+00:00
-- url     : https://prove2.me/submissions/8766f3f1-9abc-4e51-a5c5-a10a8d8e15b8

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
import Definitions.hex_59.hex_d1.Def_RectangleTilingsOrdinaryNativeOwnerNode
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
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_82.hex_bf.Def_RectangleTilingsJointNativeOwnerReceivers
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_de.hex_de.Def_RectangleTilingsStartingCollarTrimmedInput
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_f8.hex_7b.Def_RectangleTilingsStartingCollarLandingChart
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_a3.hex_00.Def_RectangleTilingsNativeArmRoof
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_b1.hex_d4.Def_RectangleTilingsActualEventCountBudget
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_de.hex_61.Def_RectangleTilingsActualStartingSlots
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Theorems.hex_73.hex_43.Thm_ContinuousRectangleTilings_FixedApertureBentExit_exists_wallEligibleNativeAuxiliaryBranch
import Theorems.hex_2d.hex_81.Thm_ContinuousRectangleTilings_OpenCornerExteriorMode_nativeObstacle_eq_terminals_union_arms

/-! Read both positive path certificates directly from the prepared native geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The actual entry cores lie in the same old obstacle-and-track set
whose clear delivery collar was used for the projected exterior. -/
theorem nativePath_enter_subset_old {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (fat : ℕ) (hT : fat ≤ T) (hPad : fat ≤ pad) (hf : fat ≤ f 1) (hFL : f 0 + fat ≤ L 0)
    (hL : ∀ j, f j ≤ L j) (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    let a := openCornerAnchor F s
    let old := (mode.nativeObstacle a s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
    ∀ t, (↑((X t).native.literalArmCore.finsetCells ∪
      (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))) : Set (Site 3)) ⊆ old := by
  intro a old t x hx
  rcases Finset.mem_union.mp hx with h | h
  · left
    have ht : axis t ≠ 2 := OpenCornerExteriorMode.hasExit_ne_vertical ((hTag _).mpr ⟨t, rfl⟩)
    have hs := (((X t).literalArmShell fat ht hT hPad hf hFL).nested
      (Int.natCast_nonneg fat)).finsetCells_subset h
    change x ∈ mode.nativeObstacle a s f L
    rw [mode.nativeObstacle_eq_terminals_union_arms a s f L hL axis hTag]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hs⟩)
  · exact Or.inr ⟨t, h⟩



end ContinuousRectangleTilings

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



end ContinuousRectangleTilings

end

/-! The prepared physical paths return both periodic core and wall-eligible native certificates. -/
set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem exists_wallPreparedNativePathCertificates {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (ambient F R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (M fat pathWidth wing reserve : ℕ) (plane : ℤ)
    (hMT : M ∣ T) (hMW : M ∣ wing)
    (hT : max fat pathWidth ≤ T) (hPad : max fat pathWidth ≤ pad)
    (hf : ∀ j, max fat pathWidth ≤ f j) (hFL : ∀ j, f j + max fat pathWidth ≤ L j)
    (hTurn : max fat pathWidth ≤ turnMargin) (hSpan : ∀ t, max fat pathWidth ≤ (X t).native.span)
    (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j)
    (hReserve : reserve < fat) (hTurnCut : ∀ t, (reserve : ℤ) < cut t) :
    let a := openCornerAnchor F s
    let A := openCornerArenas a s f L
    let old := (mode.nativeObstacle a s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
    let before := nativeBeforeLanding R (s 2) plane
    let path (t : I) := (X t).nativePathCore R wing plane
    let land (t : I) := nativeLandingRoom R T wing (X t).far (s 2) plane
    (∀ j, if s j then a j = ambient.upper j ∨ a j < ambient.upper j - (reserve : ℤ)
      else a j = ambient.lower j ∨ ambient.lower j + (reserve : ℤ) < a j) →
    (∀ j, if s j then ambient.lower j + (reserve : ℤ) < R.lower j else R.upper j < ambient.upper j - (reserve : ℤ)) →
    (∀ t j, j ≠ (2 : Fin 3) → ambient.lower j + (reserve : ℤ) < (land t).lower j ∧
      (land t).upper j < ambient.upper j - (reserve : ℤ)) →
    (∀ v, (A.terminalBoxes v).IsNestedIn R) → (∀ t, path t ⊆ R.finsetCells) →
    (∀ x ∈ old, if s 2 then plane ≤ x 2 else x 2 < plane) →
    (∀ t, Disjoint (nativeDeliveryCollar before T (X t).far (s 2)).cells old) →
    (∀ t, ((max fat pathWidth : ℕ) : ℤ) ≤ (nativeDeliveryEnd before T (X t).far (s 2)).2 -
      (nativeDeliveryEnd before T (X t).far (s 2)).1) →
    (if s 2 then ((max fat pathWidth : ℕ) : ℤ) ≤ plane - R.lower 2 else
      ((max fat pathWidth : ℕ) : ℤ) ≤ R.upper 2 - plane) →
    (∀ t, Nonempty (CohortCoreCover M pathWidth (path t)) ∧
      (∃ N : NativeAuxiliaryBranch fat (if axis t = 0 then A.footprint.finsetCells else A.gTerminal) (path t) (land t),
        (∀ p, EarlyWallReserve.EligibleBox ambient (N.chart.cell p) reserve) ∧
        ∀ p, EarlyWallReserve.EligibleBox ambient (N.inputChart.box p) reserve) ∧
      (axis t = 1 → ∀ w u : Fin 2 → ℕ, f 1 + w 0 + fat ≤ L 1 → f 2 + w 1 + fat ≤ L 2 →
        let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
        ∃ N : NativeAuxiliaryBranch fat C.remainingG (path t) (land t),
          (∀ p, EarlyWallReserve.EligibleBox ambient (N.chart.cell p) reserve) ∧
          ∀ p, EarlyWallReserve.EligibleBox ambient (N.inputChart.box p) reserve)) := by
  intro a A old before path land hNear hFar hTang hTerms hPath hOld hSafe hDepth hLand t
  let width := max fat pathWidth
  have hL (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hFL j)
  have hThin (k : ℕ) (hk : k ≤ width) : ∀ j, f j + k ≤ L j :=
    fun j => (Nat.add_le_add_left hk _).trans (hFL j)
  have hEnter := nativePath_enter_subset_old banned mode F f L s axis cut X width hT hPad (hf 1)
    (hFL 0) hL hTag t
  have hAxis : axis t ≠ 2 := OpenCornerExteriorMode.hasExit_ne_vertical ((hTag _).mpr ⟨t, rfl⟩)
  let enter := (X t).native.literalArmCore.finsetCells ∪ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))
  have hInside (x : Site 3) (hx : x ∈ enter) : if s 2 then plane ≤ x 2 else x 2 < plane := hOld x (hEnter hx)
  have hClear : Disjoint enter (nativeDeliveryCollar before T (X t).far (s 2)).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    exact Set.disjoint_left.mp (hSafe t) (((nativeDeliveryCollar before T (X t).far (s 2)).mem_finsetCells_iff x).mp h)
      (hEnter hx)
  have hVert (k : ℕ) (hk : k ≤ width) :
      if s 2 then (k : ℤ) ≤ plane - R.lower 2 else (k : ℤ) ≤ R.upper 2 - plane := by
    have h := Int.ofNat_le.mpr hk
    cases hs : s 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hLand ⊢ <;> exact h.trans hLand
  have hp := le_max_right fat pathWidth
  have hf' := le_max_left fat pathWidth
  refine ⟨⟨(X t).nativePathCoreCover R wing plane M pathWidth hAxis (hp.trans hT) (hp.trans hPad)
    (hp.trans (hf 1)) (hThin _ hp 0) (hp.trans (hSpan t)) (hp.trans hTurn) hMT hMW
    ((Int.ofNat_le.mpr hp).trans (hDepth t)) (hVert _ hp) hInside hClear⟩, ?_⟩
  exact (X t).exists_wallEligibleNativeAuxiliaryBranch ambient R wing plane fat reserve hAxis
    (hf'.trans hT) (hf'.trans hPad) (fun j => hf'.trans (hf j)) (hThin _ hf') (hf'.trans (hSpan t)) (hf'.trans hTurn)
    hReserve (hTurnCut t) hNear hFar (hTang t) hTerms (hPath t)
    ((Int.ofNat_le.mpr hf').trans (hDepth t)) (hVert _ hf') hInside hClear

end ContinuousRectangleTilings

end

/-! Literal scheduled-event slots carry wall-eligible, unshifted upper charts. -/
set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 17500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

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

theorem exists_wallActualNativeEventPathCertificates_p2mProof_8c6e6b577c94 {ι J : Type} [Fintype J]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (F R : ↥S → HalfOpenLatticeBox 3) (f L : ↥S → Fin 3 → ℕ) (s : ↥S → Fin 3 → Bool)
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
    (cut : Slot S level len start top → ℤ) :
    let I := Slot S level len start top
    let own := eventOwner S level len start top
    let dir := LiteralCohortTags.axis S level len start top
    ∀ (X : ∀ t : I, FixedApertureBentExit J banned T pad minSpan turnMargin extra
      (F (own t)) (f (own t)) (L (own t)) (s (own t)) (dir t) (cut t))
      (A : ι → OpenCornerArenas)
      (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
      (M fat width wing reserve : ℕ) (plane : ↥S → ℤ),
      let a (v : ↥S) := openCornerAnchor (F v) (s v)
      let mode (v : ↥S) := eventMode S level len start top v.val
      let Jv (v : ↥S) := ↥(nativeNodeSlots S level len start top v)
      let Y (v : ↥S) (t : Jv v) := transportNativeOwnerExit X
        ((mem_nativeNodeSlots S level len start top).mp t.property)
      let old (v : ↥S) := ((mode v).nativeObstacle (a v) (s v) (f v) (L v) : Set (Site 3)) ∪
        {x | ∃ t : Jv v, x ∈ (Y v t).native.bentTrackCells (Y v t).far (openCornerTurnAxis (dir t.val))}
      let before (v : ↥S) := nativeBeforeLanding (R v) (s v 2) (plane v)
      let path (t : I) := (X t).nativePathCore (R (own t)) wing (plane (own t))
      let foot (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      (∀ v, A v.val = openCornerArenas (a v) (s v) (f v) (L v)) →
      (∀ i, let v := own i.val
        C i = ⟨a v, s v, f v, L v, (C i).collarWidth, (C i).extensionWidth⟩) →
      M ∣ T → M ∣ wing → max fat width ≤ T → max fat width ≤ pad →
      (∀ v j, max fat width ≤ f v j ∧ f v j + max fat width ≤ L v j) →
      max fat width ≤ turnMargin → (∀ t, max fat width ≤ (X t).native.span) →
      (∀ v x, x ∈ old v → if s v 2 then plane v ≤ x 2 else x 2 < plane v) →
      (∀ v (t : Jv v), Disjoint (nativeDeliveryCollar (before v) T (Y v t).far (s v 2)).cells (old v)) →
      (∀ v (t : Jv v), ((max fat width : ℕ) : ℤ) ≤
        (nativeDeliveryEnd (before v) T (Y v t).far (s v 2)).2 -
          (nativeDeliveryEnd (before v) T (Y v t).far (s v 2)).1) →
      (∀ v, if s v 2 then ((max fat width : ℕ) : ℤ) ≤ plane v - (R v).lower 2
        else ((max fat width : ℕ) : ℤ) ≤ (R v).upper 2 - plane v) →
      (∀ i, f (own i.val) 1 + (C i).collarWidth 0 + fat ≤ L (own i.val) 1) →
      (∀ i, f (own i.val) 2 + (C i).collarWidth 1 + fat ≤ L (own i.val) 2) →
      reserve < fat → (∀ t, (reserve : ℤ) < cut t) →
      (∀ v j, if s v j then a v j = B.upper j ∨ a v j < B.upper j - (reserve : ℤ)
        else a v j = B.lower j ∨ B.lower j + (reserve : ℤ) < a v j) →
      (∀ v j, if s v j then B.lower j + (reserve : ℤ) < (R v).lower j else (R v).upper j < B.upper j - (reserve : ℤ)) →
      (∀ t j, j ≠ (2 : Fin 3) → let S := nativeLandingRoom (R (own t)) T wing (X t).far (s (own t) 2) (plane (own t))
        B.lower j + (reserve : ℤ) < S.lower j ∧ S.upper j < B.upper j - (reserve : ℤ)) →
      (∀ v p, ((openCornerArenas (a v) (s v) (f v) (L v)).terminalBoxes p).IsNestedIn (R v)) →
      (∀ t, path t ⊆ (R (own t)).finsetCells) →
      ∀ t : I, Nonempty (CohortCoreCover M width (path t)) ∧
        ∃ N : NativeAuxiliaryBranch fat (slotTrimmedInput S level len start top foot carrier C t)
          (path t) (nativeLandingRoom (R (own t)) T wing (X t).far (s (own t) 2) (plane (own t))),
          (∀ p, EarlyWallReserve.EligibleBox B (N.chart.cell p) reserve) ∧
          ∀ p, EarlyWallReserve.EligibleBox B (N.inputChart.box p) reserve := by
  classical
  intro I own dir X A C M fat width wing reserve plane a mode Jv Y old before path foot carrier
    hA hCEq hMT hMW hT hPad hSize hTurn hSpan hOld hCollar hDepth hLanding hCY hCZ hRes hCut hNear hFar hTang hTerms hPath t
  let v := own t
  let u : Jv v := ⟨t, (mem_nativeNodeSlots S level len start top).mpr rfl⟩
  have hDirs : ∀ j, (mode v).hasExit j ↔ ∃ p : Jv v, dir p.val = j :=
    (nativeNodeSlots_modes S level len start top v).1
  have hSp (p : Jv v) : max fat width ≤ (Y v p).native.span := by
    have he := (transportNativeOwnerExit_readback X
      ((mem_nativeNodeSlots S level len start top).mp p.property)).2.1
    exact he.symm ▸ hSpan p.val
  have hYGeom (p : Jv v) :
      let land := nativeLandingRoom (R v) T wing (Y v p).far (s v 2) (plane v)
      ∀ j ≠ (2 : Fin 3), B.lower j + (reserve : ℤ) < land.lower j ∧ land.upper j < B.upper j - (reserve : ℤ) := by
    intro land j hj
    have hOwner := (mem_nativeNodeSlots S level len start top).mp p.property
    have hFarRead := (transportNativeOwnerExit_readback X hOwner).1
    have hOwner' : own p.val = v := hOwner
    change B.lower j + (reserve : ℤ) < (nativeLandingRoom (R v) T wing (Y v p).far (s v 2) (plane v)).lower j ∧
      (nativeLandingRoom (R v) T wing (Y v p).far (s v 2) (plane v)).upper j < B.upper j - (reserve : ℤ)
    dsimp only [Y]
    rw [hFarRead]
    have hh := hTang p.val j hj
    change B.lower j + (reserve : ℤ) <
        (nativeLandingRoom (R (own p.val)) T wing (X p.val).far (s (own p.val) 2) (plane (own p.val))).lower j ∧
      (nativeLandingRoom (R (own p.val)) T wing (X p.val).far (s (own p.val) 2) (plane (own p.val))).upper j <
        B.upper j - (reserve : ℤ) at hh
    let valid (z : ↥S) :=
      let A := nativeLandingRoom (R z) T wing (X p.val).far (s z 2) (plane z)
      B.lower j + (reserve : ℤ) < A.lower j ∧ A.upper j < B.upper j - (reserve : ℤ)
    exact Eq.mp (congrArg valid hOwner') hh
  have hYPath (p : Jv v) : (Y v p).nativePathCore (R v) wing (plane v) ⊆ (R v).finsetCells := by
    have hOwner := (mem_nativeNodeSlots S level len start top).mp p.property
    have hOwner' : own p.val = v := hOwner
    dsimp only [Y]
    rw [transportOwnerExit_path X hOwner]
    have hh := hPath p.val
    change (X p.val).nativePathCore (R (own p.val)) wing (plane (own p.val)) ⊆ (R (own p.val)).finsetCells at hh
    let valid (z : ↥S) := (X p.val).nativePathCore (R z) wing (plane z) ⊆ (R z).finsetCells
    exact Eq.mp (congrArg valid hOwner') hh
  have h := exists_wallPreparedNativePathCertificates banned (mode v) B (F v) (R v) (f v) (L v) (s v)
    (fun p : Jv v => dir p.val) (fun p => cut p.val) (Y v) M fat width wing reserve (plane v)
    hMT hMW hT hPad (fun j => (hSize v j).1) (fun j => (hSize v j).2) hTurn hSp hDirs hRes (fun p => hCut p.val)
    (hNear v) (hFar v) (fun p => hYGeom p) (hTerms v) hYPath
    (hOld v) (hCollar v) (hDepth v) (hLanding v) u
  have hDef : Y v u = X t := by
    unfold Y transportNativeOwnerExit u v
    rfl
  dsimp only at h
  rw [hDef] at h
  refine ⟨h.1, ?_⟩
  by_cases ht : t ∈ startingCollarSlots S level len start top
  · let d : ↥(startingCollarSlots S level len start top) := ⟨t, ht⟩
    have hAxis : dir t = 1 := startingSlot_axis S level len start top d
    have hy := h.2.2 hAxis (C d).collarWidth (C d).extensionWidth (hCY d) (hCZ d)
    have hRead : slotTrimmedInput S level len start top foot carrier C t =
        (⟨a v, s v, f v, L v, (C d).collarWidth, (C d).extensionWidth⟩ : StartingColumnCollar).remainingG := by
      unfold slotTrimmedInput
      rw [dif_pos ht]
      exact congrArg StartingColumnCollar.remainingG (hCEq d)
    rw [hRead]
    exact hy
  · have hFit (j : Fin 3) : f v j ≤ L v j := (Nat.le_add_right _ _).trans (hSize v j).2
    have hg := (openCornerArenas_partitions (a v) (s v) (f v) (L v) hFit).gTerminal_eq
    have hRead : slotTrimmedInput S level len start top foot carrier C t =
        if dir t = 0 then (A v.val).footprint.finsetCells
        else (openCornerArenas (a v) (s v) (f v) (L v)).gTerminal := by
      unfold slotTrimmedInput
      rw [dif_neg ht]
      change (if t.val.2 then foot v.val else carrier v.val \ foot v.val) = _
      cases hb : t.val.2
      · simp [dir, LiteralCohortTags.axis, hb, foot, carrier, hA v, hg]
      · simp [dir, LiteralCohortTags.axis, hb, foot]
    rw [hRead, hA v]
    exact h.2.1

end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_wallActualNativeEventPathCertificates_p2mProof_8c6e6b577c94 := @ContinuousRectangleTilings.LiteralCohortTags.exists_wallActualNativeEventPathCertificates_p2mProof_8c6e6b577c94
