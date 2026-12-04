-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_chosenStartingReceiver_withSlack_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:38:00.894645+00:00
-- url     : https://prove2.me/submissions/ccbdc306-d094-4f03-95e1-275daf7c5b37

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
import Mathlib.Tactic.FinCases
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
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
import Definitions.hex_f8.hex_7b.Def_RectangleTilingsStartingCollarLandingChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_a3.hex_00.Def_RectangleTilingsNativeArmRoof
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Theorems.hex_86.hex_72.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_compiledStartingReceiver_three

/-! The exact finite grid of an exceptional native node and its staggered tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton







theorem bentTrackChartLevels_card {I : Type} [Fintype I] (A : HalfOpenLatticeBox 3)
    (B : I → HalfOpenLatticeBox 3) (j : Fin 3) :
    (bentTrackChartLevels A B j).card ≤ 2 + 2 * Fintype.card I := by
  classical
  let S := Finset.univ.biUnion (fun k : I => {(B k).lower j, (B k).upper j})
  have hs : S.card ≤ 2 * Fintype.card I := calc
    _ ≤ ∑ k : I, ({(B k).lower j, (B k).upper j} : Finset ℤ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : I, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_insert_le _ _)
    _ = _ := by simp [Nat.mul_comm]
  have hu := Finset.card_insert_le (A.upper j) S
  have hl := Finset.card_insert_le (A.lower j) (insert (A.upper j) S)
  change (insert (A.lower j) (insert (A.upper j) S)).card ≤ _
  omega



theorem nativeBentChart_remove_exact {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t)) (far : I → Site 3)
    (A : HalfOpenLatticeBox 3) :
    (cohortCommonExterior A Finset.univ (nativeBentChartBoxes mode F f L s axis E far) : Set (Site 3)) =
      A.cells \ ((mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
        {x | ∃ t, x ∈ (E t).bentTrackCells (far t) (openCornerTurnAxis (axis t))}) := by
  classical
  ext x
  simp only [cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
    true_and, HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | inl v =>
      exact Or.inl (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _,
        ((mode.obstacleBoxes (openCornerAnchor F s) s f L v).mem_finsetCells_iff x).mpr hp⟩)
    | inr p =>
      refine Or.inr ⟨p.1, ?_⟩
      rw [← (E p.1).trackBox_cover]
      exact Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _,
        ((E p.1).trackBox (far p.1) (openCornerTurnAxis (axis p.1)) p.2 |>.mem_finsetCells_iff x).mpr hp⟩
  · rintro (hn | ⟨t, ht⟩)
    · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hn
      exact ⟨Sum.inl v, ((mode.obstacleBoxes (openCornerAnchor F s) s f L v).mem_finsetCells_iff x).mp hv⟩
    · rw [← (E t).trackBox_cover] at ht
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp ht
      exact ⟨Sum.inr (t, v), ((E t).trackBox (far t) (openCornerTurnAxis (axis t)) v |>.mem_finsetCells_iff x).mp hv⟩





end ContinuousRectangleTilings

end

/-! Exact exterior chart of widened native handoffs. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



theorem nativeLandingChart_remove_exact {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F A : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (axis : I → Fin 3) (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3) (wing : ℕ) (cut : ℤ) :
    let before := nativeBeforeLanding A (s 2) cut
    let old := (cohortCommonExterior A Finset.univ (nativeBentChartBoxes mode F f L s axis E far) : Set (Site 3))
    (cohortCommonExterior A Finset.univ (nativeLandingChartBoxes mode F A f L s axis E far wing cut) : Set (Site 3)) =
      old \ {x | ∃ t, x ∈ (nativeLandingRoom A T wing (far t) (s 2) cut).cells ∨
        x ∈ (nativeDeliveryColumn before T (far t) (s 2)).cells} := by
  classical
  intro before old
  ext x
  simp only [old, cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
    true_and, HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨⟨hx, fun ⟨t, ht⟩ => h ⟨Sum.inl t, ht⟩⟩, ?_⟩
    rintro ⟨t, ht | ht⟩
    · exact h ⟨Sum.inr (t, true), ht⟩
    · exact h ⟨Sum.inr (t, false), ht⟩
  · rintro ⟨⟨hx, h₁⟩, h₂⟩
    refine ⟨hx, ?_⟩
    rintro ⟨t, ht⟩
    cases t with
    | inl t => exact h₁ ⟨t, ht⟩
    | inr t =>
      rcases t with ⟨t, b⟩
      cases b
      · exact h₂ ⟨t, Or.inr ht⟩
      · exact h₂ ⟨t, Or.inl ht⟩









end ContinuousRectangleTilings

end

/-! A literal native window sitting in the lower transverse corner of the far face. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings



/-- Before the far plane, the original obstacles and narrow deliveries
end at the landing cut. On the far plane, the wide landings stay away
from the chosen corner in coordinate zero. -/
theorem nativeFreeCornerWindow_geometry {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3) (wing : ℕ) (cut width : ℤ)
    (hW : 0 < width) (hR : ∀ j ≠ (2 : Fin 3), R.lower j + width ≤ R.upper j)
    (hCutL : R.lower 2 < cut) (hCutU : cut < R.upper 2)
    (hBand : ∀ x ∈ (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (E t).bentTrackCells (far t) (openCornerTurnAxis (axis t))},
      if s 2 then cut + 1 ≤ x 2 else x 2 + 1 < cut)
    (hClear : ∀ t, R.lower 0 + width ≤ (nativeLandingRoom R T wing (far t) (s 2) cut).lower 0) :
    let W := nativeFreeCornerWindow R (s 2) width
    let U := cohortCommonExterior R Finset.univ (nativeLandingChartBoxes mode F R f L s axis E far wing cut)
    W.IsNestedIn R ∧ (∀ j, W.lower j < W.upper j) ∧
      (if s 2 then W.lower 2 = R.lower 2 else W.upper 2 = R.upper 2) ∧
      (∀ j ≠ (2 : Fin 3), W.lower j = R.lower j ∧ W.upper j = R.lower j + width) ∧
      W.finsetCells ⊆ U := by
  intro W U
  have hTang (j : Fin 3) (hj : j ≠ 2) : W.lower j = R.lower j ∧ W.upper j = R.lower j + width := by
    simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  have hNest (j : Fin 3) : R.lower j ≤ W.lower j ∧ W.lower j ≤ W.upper j ∧ W.upper j ≤ R.upper j := by
    by_cases hj : j = 2
    · subst j
      cases hs : s 2 <;> simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, hs] <;> omega
    · obtain ⟨hlo, hhi⟩ := hTang j hj
      rw [hlo, hhi]
      exact ⟨le_rfl, by omega, hR j hj⟩
  have hPos (j : Fin 3) : W.lower j < W.upper j := by
    by_cases hj : j = 2
    · subst j
      cases hs : s 2 <;> simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, hs]
    · obtain ⟨hl, hu⟩ := hTang j hj
      rw [hl, hu]
      omega
  refine ⟨hNest, hPos, ?_, hTang, ?_⟩
  · cases hs : s 2 <;> simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, hs]
  · intro x hx
    have hxW := (W.mem_finsetCells_iff x).mp hx
    have hxR : x ∈ R.cells := fun j => ⟨(hNest j).1.trans (hxW j).1,
      (hxW j).2.trans_le (hNest j).2.2⟩
    have hxZ : if s 2 then x 2 = R.lower 2 else x 2 + 1 = R.upper 2 := by
      have h := hxW 2
      cases hs : s 2 <;> simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, hs] at h ⊢ <;> omega
    change x ∈ (U : Set (Site 3))
    rw [show (U : Set (Site 3)) = _ from nativeLandingChart_remove_exact mode F R f L s axis E far wing cut,
      nativeBentChart_remove_exact]
    refine ⟨⟨hxR, fun hxN => ?_⟩, ?_⟩
    · have h := hBand x hxN
      cases hs : s 2 <;> simp [hs] at h hxZ <;> omega
    · rintro ⟨t, h | h⟩
      · have hx0 := (hxW 0).2
        rw [(hTang 0 (by decide)).2] at hx0
        exact (not_le_of_gt (lt_of_lt_of_le hx0 (hClear t))) (h 0).1
      · have hc := h 2
        cases hs : s 2 <;> simp [nativeDeliveryColumn, nativeDeliveryEnd, nativeBeforeLanding,
          HalfOpenLatticeBox.axisSlab, hs] at hc hxZ <;> omega

end ContinuousRectangleTilings

end

/-! Exact removal and reinsertion of the periodic starting wrapper. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

theorem FixedApertureBentExit.startingLandingExterior_eq_sdiff
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (A : HalfOpenLatticeBox 3) (wing : ℕ) (level : ℤ) :
    let C : StartingColumnCollar := ⟨openCornerAnchor F s, s, f, L, w, u⟩
    let plain := nativeLandingChartBoxes .startingParked F A f L s (fun _ : Unit => (1 : Fin 3))
      (fun _ => X.native) (fun _ => X.far) wing level
    cohortCommonExterior A Finset.univ (X.startingLandingBoxes w u A wing level) =
      (cohortCommonExterior A Finset.univ plain) \ C.freeWrapper.finsetCells := by
  classical
  intro C plain
  ext x
  simp only [cohortCommonExterior, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, hn⟩
    exact ⟨⟨ha, fun ⟨t, ht⟩ => hn ⟨Sum.inr t, ht⟩⟩, fun hw => hn ⟨Sum.inl (), hw⟩⟩
  · rintro ⟨⟨ha, hn⟩, hw⟩
    refine ⟨ha, ?_⟩
    rintro ⟨t | t, ht⟩
    · exact hw ht
    · exact hn ⟨t, ht⟩





end ContinuousRectangleTilings

end

/-! The starting free wrapper inherits its literal periodic-cell widths and far clearances. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem StartingColumnCollar.wrapperRemainder_widths_ge (C : StartingColumnCollar) (width : ℕ)
    (hF : ∀ j, width ≤ C.footprintWidth j) (hW : ∀ j, width ≤ C.collarWidth j)
    (hU : width ≤ C.extensionWidth 0) :
    ∀ k j, (width : ℤ) ≤ (C.wrapperRemainder k).upper j - (C.wrapperRemainder k).lower j := by
  intro k j
  have hk : k = 0 ∨ k = 1 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hk with rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals simp [StartingColumnCollar.wrapperRemainder, openCornerRect, openCornerBox_width, Nat.cast_add]
  · exact hU
  · exact_mod_cast hF 1
  · exact_mod_cast hF 2
  · exact hU
  · exact hW 0
  · exact hW 1

/-- The extra starting wrapper is strictly behind the literal internal
plane and strictly away from the outward zero-axis wall. Thus it
preserves the required last-interval depth of the old native chart. -/
theorem StartingColumnCollar.freeWrapper_farCutMargins (C : StartingColumnCollar)
    (lo hi : Site 3) (z : ℤ) (depth : ℕ)
    (h0 : (C.footprintWidth 0 : ℤ) + C.extensionWidth 0 < hi 0)
    (h2 : (C.footprintWidth 2 : ℤ) + C.collarWidth 1 ≤ z)
    (hDepth : z + (depth : ℤ) ≤ hi 2) :
    let R := openCornerBox C.anchor C.reflected lo hi
    let W := C.freeWrapper
    (if C.reflected 0 then R.lower 0 < W.lower 0 else W.upper 0 < R.upper 0) ∧
      ∀ x, x = W.lower 2 ∨ x = W.upper 2 →
        if C.reflected 2 then (depth : ℤ) ≤ x - R.lower 2 else (depth : ℤ) ≤ R.upper 2 - x := by
  intro R W
  constructor
  · cases hs : C.reflected 0 <;> simp [R, W, StartingColumnCollar.freeWrapper, openCornerRect, openCornerBox, hs,
      Nat.cast_add] <;> omega
  · intro x hx
    cases hs : C.reflected 2 <;> simp [R, W, StartingColumnCollar.freeWrapper, openCornerRect, openCornerBox, hs,
      Nat.cast_add] at hx ⊢ <;> rcases hx with h | h <;> omega

end ContinuousRectangleTilings

end

/-! Periodic collar widths with count-independent clearance from actual native cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

/-- Choose the three new oriented endpoints of the collar as literal
periodic offsets. The two free extensions use the same x offset. -/
theorem exists_wrapperWidths_avoiding
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (M : ℕ+) (fat K : ℕ)
    (levels : Fin 3 → Finset ℤ) (need : Fin 3 → ℕ)
    (hCount : ∀ j, (levels j).card ≤ K) :
    ∃ C : StartingColumnCollar,
      C.anchor = a ∧ C.reflected = s ∧ C.footprintWidth = f ∧ C.carrierWidth = L ∧
      C.extensionWidth 0 = C.extensionWidth 1 ∧
      let delta (j : Fin 3) := (![C.extensionWidth 0, C.collarWidth 0, C.collarWidth 1] : Fin 3 → ℕ) j
      (∀ j, need j ≤ delta j ∧ delta j < need j + endpointAvoidanceWidth K M fat ∧ (M : ℕ) ∣ delta j) ∧
      (∀ j p, p ∈ levels j →
        (fat : ℤ) < |physicalChartCut a s j ((f j : ℤ) + delta j) - p|) := by
  classical
  let pull (j : Fin 3) (p : ℤ) := if s j then a j - p else p - a j
  let pullLevels (j : Fin 3) := (levels j).image (pull j)
  have result (j : Fin 3) : ∃ n : ℕ,
      need j ≤ n ∧ n < need j + endpointAvoidanceWidth K M fat ∧ (M : ℕ) ∣ n ∧
      ∀ p ∈ levels j, (fat : ℤ) < |physicalChartCut a s j ((f j : ℤ) + n) - p| := by
    obtain ⟨z, hLo, hHi, hMod, hGap⟩ := exists_residueCorrect_avoiding_endpoints (pullLevels j) K M fat
      ((f j : ℤ) + need j) (f j) (Finset.card_image_le.trans (hCount j)) M.pos
    let n := (z - (f j : ℤ)).toNat
    have hn : (n : ℤ) = z - (f j : ℤ) := Int.toNat_of_nonneg (by omega)
    have hD : (M : ℤ) ∣ (n : ℤ) := by
      rw [hn]
      apply Int.modEq_zero_iff_dvd.mp
      simpa only [sub_self] using hMod.sub (Int.ModEq.refl (f j : ℤ))
    refine ⟨n, by omega, by omega, Int.natCast_dvd_natCast.mp hD, ?_⟩
    intro p hp
    have h := hGap (pull j p) (Finset.mem_image_of_mem _ hp)
    rw [show (f j : ℤ) + n = z by omega]
    cases hs : s j
    · simpa only [pull, physicalChartCut, hs, Bool.false_eq_true, if_false, sub_sub_eq_add_sub, add_comm] using h
    · simp only [pull, physicalChartCut, hs, if_true] at h ⊢
      rwa [show a j - z - p = -(z - (a j - p)) by ring, abs_neg]
  choose n hLo hHi hDiv hSep using result
  let C : StartingColumnCollar := ⟨a, s, f, L, ![n 1, n 2], fun _ => n 0⟩
  refine ⟨C, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hN (j : Fin 3) :
      (![C.extensionWidth 0, C.collarWidth 0, C.collarWidth 1] : Fin 3 → ℕ) j = n j := by
    fin_cases j <;> rfl
  refine ⟨?_, ?_⟩
  · intro j
    simp only [hN j]
    exact ⟨hLo j, hHi j, hDiv j⟩
  · intro j p hp
    simpa only [hN j] using hSep j p hp

end ContinuousRectangleTilings.StartingColumnCollar

end

/-! Keep the quantitative upper bounds of actual collar offset selection. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- Select actual starting offsets with a prescribed leftover guard.
The new cuts still avoid only the fixed local chart levels. -/
theorem FixedApertureBentExit.exists_startingCollar_on_actualLanding_withSlack
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (A : HalfOpenLatticeBox 3) (wing fat slack : ℕ) (level : ℤ) (M : ℕ+)
    (need : Fin 3 → ℕ)
    (hReserve : ∀ j, f j + need j + endpointAvoidanceWidth 24 M fat + (fat + slack) ≤ L j) :
    let a := openCornerAnchor F s
    let plain := nativeLandingChartBoxes .startingParked F A f L s (fun _ : Unit => (1 : Fin 3))
      (fun _ => X.native) (fun _ => X.far) wing level
    let levels (j : Fin 3) := bentTrackChartLevels A plain j ∪ nativeRawPhysicalLevels a s f L j
    ∃ w u : Fin 2 → ℕ, u 0 = u 1 ∧
      let delta (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
      (∀ j, need j ≤ delta j ∧ (M : ℕ) ∣ delta j ∧ f j + delta j + (fat + slack) ≤ L j) ∧
      (∀ j p, p ∈ levels j → (fat : ℤ) < |physicalChartCut a s j ((f j : ℤ) + delta j) - p|) := by
  classical
  intro a plain levels
  have hRaw (j : Fin 3) : (nativeRawPhysicalLevels a s f L j).card ≤ 4 := by
    apply Finset.card_image_le.trans
    calc
      _ ≤ ({(f j : ℤ), (L j : ℤ), (openCornerReach f L j : ℤ)} : Finset ℤ).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({(L j : ℤ), (openCornerReach f L j : ℤ)} : Finset ℤ).card + 1) + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ 4 := by
        have hc := Finset.card_insert_le (L j : ℤ) ({(openCornerReach f L j : ℤ)} : Finset ℤ)
        simp only [Finset.card_singleton] at hc
        omega
  have hCount (j : Fin 3) : (levels j).card ≤ 24 := by
    have h := Finset.card_union_le (bentTrackChartLevels A plain j) (nativeRawPhysicalLevels a s f L j)
    change (levels j).card ≤ _ at h
    have hc := bentTrackChartLevels_card A plain j
    have hr := hRaw j
    simp at hc
    omega
  obtain ⟨C, _, _, _, _, hSame, hWidth, hSep⟩ :=
    StartingColumnCollar.exists_wrapperWidths_avoiding a s f L M fat 24 levels need hCount
  refine ⟨C.collarWidth, C.extensionWidth, hSame, ?_, hSep⟩
  intro j
  obtain ⟨hl, hu, hd⟩ := hWidth j
  have hr := hReserve j
  exact ⟨hl, hd, by omega⟩

end ContinuousRectangleTilings

end

/-! The literal far corner remains free after starting-column protection. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

/-- The free receiver window is a literal one-layer corner of the
native room. The starting wrapper lies entirely before the landing
cut, so the same wide corner works after it is reserved. -/
theorem FixedApertureBentExit.startingFreeCornerWindow_geometry
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (R : HalfOpenLatticeBox 3) (wing : ℕ) (level width : ℤ)
    (hW : 0 < width) (hR : ∀ j ≠ (2 : Fin 3), R.lower j + width ≤ R.upper j)
    (hCutL : R.lower 2 < level) (hCutU : level < R.upper 2)
    (hBand : ∀ x ∈ (OpenCornerExteriorMode.startingParked.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
      (X.native.bentTrackCells X.far 0 : Set (Site 3)), if s 2 then level + 1 ≤ x 2 else x 2 + 1 < level)
    (hClear : R.lower 0 + width ≤ (nativeLandingRoom R T wing X.far (s 2) level).lower 0)
    (hLevel : if s 2 then level + (f 2 : ℤ) + w 1 ≤ openCornerAnchor F s 2
      else openCornerAnchor F s 2 + (f 2 : ℤ) + w 1 ≤ level) :
    let W := nativeFreeCornerWindow R (s 2) width
    let U := cohortCommonExterior R Finset.univ (X.startingLandingBoxes w u R wing level)
    W.IsNestedIn R ∧ (∀ j, W.lower j < W.upper j) ∧
      (if s 2 then W.lower 2 = R.lower 2 else W.upper 2 = R.upper 2) ∧
      (∀ j ≠ (2 : Fin 3), W.lower j = R.lower j ∧ W.upper j = R.lower j + width) ∧
      W.finsetCells ⊆ U := by
  intro W U
  have hTurn : openCornerTurnAxis (1 : Fin 3) = 0 := by decide
  obtain ⟨hn, hp, hf, ht, hBase⟩ := nativeFreeCornerWindow_geometry .startingParked F R f L s
    (fun _ : Unit => (1 : Fin 3)) (fun _ => X.native) (fun _ => X.far) wing level width hW hR hCutL hCutU
    (by simpa only [hTurn, exists_const] using hBand) (fun _ => hClear)
  refine ⟨hn, hp, hf, ht, ?_⟩
  intro x hx
  change x ∈ cohortCommonExterior R Finset.univ (X.startingLandingBoxes w u R wing level)
  rw [X.startingLandingExterior_eq_sdiff]
  refine Finset.mem_sdiff.mpr ⟨hBase hx, ?_⟩
  intro hw
  have hFace := (W.mem_finsetCells_iff x).mp hx 2
  simp only [StartingColumnCollar.freeWrapper, mem_openCornerRect] at hw
  have hZ := hw.2.2.2
  cases hs : s 2 <;>
    simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, openCornerCoordinate, hs, Nat.cast_add] at hZ hFace hLevel <;>
    omega

end ContinuousRectangleTilings

end

/-! Choose actual starting collars after the ordinary wide landing is fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Select the three periodic starting-collar lengths from the actual
preceding endpoint atlas, preserving the native landing plane. The
rounded starting node then has a positive projected receiver at the
same corner as the ordinary native structure. -/
theorem TwoAxisCondition.exists_chosenStartingReceiver_withSlack_three_p2mProof_f36531fec428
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
        (lo hi : Site 3) (wing : ℕ) (z : ℤ) (need : Fin 3 → ℕ) (slack margin : ℕ),
      let anchor := openCornerAnchor F s
      let R := openCornerBox anchor s lo hi
      let level := physicalChartCut anchor s 2 z
      let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
        (fun _ => X.native) (fun _ => X.far) wing level
      let domain := cohortCommonExterior R Finset.univ plain
      let oldLevels (j : Fin 3) := bentTrackChartLevels R plain j ∪ nativeRawPhysicalLevels anchor s f L j
      let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L : Set (Site 3)) ∪
        (X.native.bentTrackCells X.far 0 : Set (Site 3))
      let before := nativeBeforeLanding R (s 2) level
      let land := nativeLandingRoom R T wing X.far (s 2) level
      let free := nativeFreeCornerWindow R (s 2) margin
      0 < T → 0 < X.native.span → fat ≤ T → fat ≤ pad → fat ≤ f 1 →
      (∀ j, 0 < f j ∧ periodicFat ≤ f j ∧ periodicFat ≤ need j) →
      (∀ j, f j + need j + endpointAvoidanceWidth 24 M fat + (fat + slack) ≤ L j) →
      (∀ j, lo j ≤ 0) → (∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j) →
      (L 2 : ℤ) + 1 ≤ z → z + ((a * M + gap : ℕ) : ℤ) ≤ hi 2 →
      (openCornerReach f L 0 : ℤ) ≤ cut →
      (∀ k, R.lower k + 1 ≤ (placedGridRoom T X.native.site).lower k ∧
        (placedGridRoom T X.native.site).upper k + 1 ≤ R.upper k) →
      (∀ k, R.lower k + 1 ≤ (placedGridRoom T X.far).lower k ∧
        (placedGridRoom T X.far).upper k + 1 ≤ R.upper k) →
      (∀ x ∈ old, if s 2 then level + 1 ≤ x 2 else x 2 + 1 < level) →
      R.lower 2 < level → level < R.upper 2 →
      (∀ j ≠ (2 : Fin 3), R.lower j < land.lower j ∧ land.upper j < R.upper j) →
      (placedGridRoom T X.far).IsNestedIn before →
      (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
      Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old →
      (∀ j x y, x ∈ oldLevels j → y ∈ oldLevels j → x < y → (fat : ℤ) ≤ y - x) →
      (∀ x ∈ bentTrackChartLevels R plain 2, if s 2 then R.lower 2 < x → ((a * M + gap : ℕ) : ℤ) ≤ x - R.lower 2
        else x < R.upper 2 → ((a * M + gap : ℕ) : ℤ) ≤ R.upper 2 - x) →
      (∀ t, if s 0 then R.lower 0 < (plain t).lower 0 else (plain t).upper 0 < R.upper 0) →
      0 < margin → (∀ j ≠ (2 : Fin 3), R.lower j + (margin : ℤ) ≤ R.upper j) →
      R.lower 0 + (margin : ℤ) ≤ land.lower 0 →
      ∃ w u : Fin 2 → ℕ, u 0 = u 1 ∧
        let C : StartingColumnCollar := ⟨anchor, s, f, L, w, u⟩
        let widths (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
        let sleeve := (nativeExitArm anchor s f L 1).finsetCells \ X.native.literalArmCore.finsetCells
        let V := (domain ∪ sleeve) \ ((C.extension 0).finsetCells ∪ (C.extension 1).finsetCells)
        (∀ j, need j ≤ widths j ∧ (M : ℕ) ∣ widths j ∧ f j + widths j + (fat + slack) ≤ L j) ∧
        (∀ j ≠ (2 : Fin 3), free.lower j = R.lower j ∧ free.upper j = R.lower j + (margin : ℤ)) ∧
        ∀ receiver : HalfOpenLatticeBox 3,
          (∀ j ≠ (2 : Fin 3), (((((22 * 22) ^ 3 + 27) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
            min (free.upper j) (receiver.upper j) - max (free.lower j) (receiver.lower j)) →
          ∃ Y : ExteriorReceiver Q M a K gap R,
            Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = height ∧
            (∀ j ≠ (2 : Fin 3), receiver.lower j ≤ Y.frame.frame.box.lower j ∧
              Y.frame.frame.box.upper j ≤ receiver.upper j) ∧
            FiniteRegionTiling Q (V ∪ Y.output) ∧ finiteRegionCharge Q Y.output = -finiteRegionCharge Q V := by
  obtain ⟨D, hD, solve⟩ := hQ.exists_compiledStartingReceiver_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, periodicFat, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, periodicFat, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ := solve a ha hPhase
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hg hH J _ banned T pad minSpan turnMargin extra F f L s cut X lo hi wing z need slack margin
    anchor R level plain domain oldLevels old before land free hT hSpan hFT hPad hF1 hF hReserve hLo hHi hZ hDepth
    hCut hNearSite hFarSite hBand hPL hPU hLand hRoom hRoomDepth hSafe hGrid hPlainDepth hStrict hMargin hWidth hMarginFit
  obtain ⟨w, u, hSame, hOffsets, hAvoid⟩ := X.exists_startingCollar_on_actualLanding_withSlack R wing fat slack level M need hReserve
  let C : StartingColumnCollar := ⟨anchor, s, f, L, w, u⟩
  have hWperiod (j : Fin 2) : periodicFat ≤ C.collarWidth j := by
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · exact (hF 1).2.2.trans (hOffsets 1).1
    · exact (hF 2).2.2.trans (hOffsets 2).1
  have hRemainder := C.wrapperRemainder_widths_ge periodicFat (fun j => (hF j).2.1)
    hWperiod
    ((hF 0).2.2.trans (hOffsets 0).1)
  have hL (j : Fin 3) : f j ≤ L j := by have h := hReserve j; omega
  have hReach (j : Fin 3) : f j + (![u 0, w 0, w 1] : Fin 3 → ℕ) j ≤ openCornerReach f L j := by
    have h := (hOffsets j).2.2
    fin_cases j <;> simp [openCornerReach] at h ⊢ <;> omega
  have hW (j : Fin 3) : ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) + 1 ≤ hi j := by
    have h := Int.ofNat_le.mpr (hReach j)
    have h' := hHi j
    fin_cases j <;> simp [Nat.cast_add] at h h' ⊢ <;> omega
  have h2 : (f 2 : ℤ) + w 1 + 1 ≤ z := by
    have h := (hOffsets 2).2.2
    change f 2 + w 1 + (fat + slack) ≤ L 2 at h
    omega
  have h2' : if s 2 then level + (f 2 : ℤ) + w 1 + 1 ≤ anchor 2 else anchor 2 + (f 2 : ℤ) + w 1 < level := by
    cases hs : s 2 <;> simp [level, physicalChartCut, hs] <;> omega
  have hNew := C.freeWrapper_farCutMargins lo hi z (a * M + gap) (by have h := hW 0; simpa [C, Nat.cast_add] using h)
    (by change (f 2 : ℤ) + w 1 ≤ z; omega) hDepth
  have hNewDepth : ∀ x ∈ bentTrackChartLevels R (X.startingLandingBoxes w u R wing level) 2,
      if s 2 then R.lower 2 < x → ((a * M + gap : ℕ) : ℤ) ≤ x - R.lower 2
      else x < R.upper 2 → ((a * M + gap : ℕ) : ℤ) ≤ R.upper 2 - x := by
    intro x hx
    simp only [bentTrackChartLevels, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | ⟨t, ht⟩
    · exact hPlainDepth _ (by simp [bentTrackChartLevels])
    · exact hPlainDepth _ (by simp [bentTrackChartLevels])
    · cases t with
      | inl t =>
        have hh := hNew.2 x ht
        change (if s 2 then ((a * M + gap : ℕ) : ℤ) ≤ x - R.lower 2
          else ((a * M + gap : ℕ) : ℤ) ≤ R.upper 2 - x) at hh
        cases hs : s 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hh ⊢ <;> exact fun _ => hh
      | inr t =>
        apply hPlainDepth x
        simp only [bentTrackChartLevels, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
          true_and, Finset.mem_singleton]
        exact Or.inr (Or.inr ⟨t, ht⟩)
  have hNewBefore (t : StartingLandingIndex) :
      if s 0 then R.lower 0 < (X.startingLandingBoxes w u R wing level t).lower 0
      else (X.startingLandingBoxes w u R wing level t).upper 0 < R.upper 0 := by
    cases t with
    | inl _ => exact hNew.1
    | inr t => exact hStrict t
  have hFreeLevel : if s 2 then level + (f 2 : ℤ) + w 1 ≤ anchor 2 else anchor 2 + (f 2 : ℤ) + w 1 ≤ level := by
    cases hs : s 2 <;> simp [level, physicalChartCut, hs] <;> omega
  obtain ⟨hFreeNest, hFreePos, hFreeFace, hFreeCorners, hFree⟩ := X.startingFreeCornerWindow_geometry w u R wing level
    margin (Int.natCast_pos.mpr hMargin) hWidth hPL hPU hBand hMarginFit hFreeLevel
  refine ⟨w, u, hSame, hOffsets, hFreeCorners, ?_⟩
  intro receiver hOverlap
  exact solve gap height hg hH X w u lo hi wing level free receiver hSame (hOffsets 0).2.1 hRemainder
    hT hSpan hFT hPad hF1 (by have h := hReserve 0; omega) hL (fun j => (hF j).1) hLo
    hHi
    (by
      have h := (hOffsets 1).2.2
      change f 1 + w 0 + (fat + slack) ≤ L 1 at h
      omega)
    (by
      have h := (hOffsets 2).2.2
      change f 2 + w 1 + (fat + slack) ≤ L 2 at h
      omega)
    hW h2' hCut
    hNearSite hFarSite hBand hPL hPU hLand hRoom hRoomDepth hSafe hGrid hAvoid hNewDepth hNewBefore
    hFreeNest hFreePos hFreeFace (fun _ hx _ => hFree hx) hOverlap

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_chosenStartingReceiver_withSlack_three_p2mProof_f36531fec428 := @ContinuousRectangleTilings.TwoAxisCondition.exists_chosenStartingReceiver_withSlack_three_p2mProof_f36531fec428
