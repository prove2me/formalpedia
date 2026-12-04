-- Prove2me | solution 1 for ContinuousRectangleTilings.FixedApertureBentExit.exists_restoredStartingLandingChart
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:17:45.443507+00:00
-- url     : https://prove2.me/submissions/520fd4ef-1c0e-4db5-8555-e57b27fbc616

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
import Definitions.hex_a3.hex_00.Def_RectangleTilingsNativeArmRoof
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_f8.hex_7b.Def_RectangleTilingsStartingCollarLandingChart
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Theorems.hex_9d.hex_00.Thm_ContinuousRectangleTilings_nativeExitArm_roof_mem_landingExterior
import Theorems.hex_95.hex_68.Thm_ContinuousRectangleTilings_ExteriorFatChart_attach_corridorSleeves

/-! Exceptional local exterior charts with zero, one or two actual native exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings



namespace OpenCornerExteriorMode





private theorem empty_hull_cells (a : Site 3) (s : Fin 3 → Bool) :
    (openCornerHull a s 0).finsetCells = ∅ := by
  ext u
  simp only [openCornerHull, mem_openCornerBox, Finset.notMem_empty, iff_false]
  intro h
  have h0 := h 0
  simp at h0
  omega





private theorem nativeObstacle_starting_eq_carrier_arm (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    startingParked.nativeObstacle a s f L = (openCornerArenas a s f L).carrier.finsetCells ∪
      (openCornerArenas a s f L).gArm.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

theorem nativeObstacle_startingParked (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) :
    startingParked.nativeObstacle a s f L = (openCornerArenas a s f L).footprint.finsetCells ∪
      (openCornerArenas a s f L).gArena := by
  let A := openCornerArenas a s f L
  have h := openCornerArenas_partitions a s f L hL
  have he : startingParked.nativeObstacle a s f L = A.carrier.finsetCells ∪ A.gArm.finsetCells :=
    nativeObstacle_starting_eq_carrier_arm a s f L
  rw [he, ← h.gArena_split, h.gTerminal_eq]
  ext u
  have hF : u ∈ A.footprint.finsetCells → u ∈ A.carrier.finsetCells := fun hu => h.footprint_inCarrier hu
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto



















end OpenCornerExteriorMode

















































end ContinuousRectangleTilings

end

/-! The exact finite grid of an exceptional native node and its staggered tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton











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

/-! The actual unit contact over a native arm, between its sleeve and the old exterior. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton











/-- A positive-width arm sleeve gives a literal roof site, and its
outward neighbour differs by a single lattice step. -/
theorem nativeExitArm_roofSample {a : Site 3} {s : Fin 3 → Bool} {f L : Fin 3 → ℕ}
    {axis : Fin 3} {g : ℤ} {core : HalfOpenLatticeBox 3}
    (hAxis : axis ≠ 2) (hg : 0 < g)
    (shell : StraightCorridorShell (nativeExitArm a s f L axis) core axis g) :
    ∃ x ∈ (nativeExitArm a s f L axis).cells \ core.cells,
      WireGridAdjacent (nativeArmRoofOutward a s f x) x := by
  let B := nativeExitArm a s f L axis
  let x := Function.update B.lower 2 (if s 2 then B.lower 2 else B.upper 2 - 1)
  have hB (j : Fin 3) : B.lower j < B.upper j := by
    by_cases hj : j = axis
    · subst j
      have h := shell.length
      change g ≤ B.upper axis - B.lower axis at h
      omega
    · have h := shell.transverse j hj none
      have hn := shell.nested hg.le j
      change g ≤ core.upper j - core.lower j at h
      change B.lower j ≤ core.lower j ∧ core.lower j ≤ core.upper j ∧ core.upper j ≤ B.upper j at hn
      omega
  have hx : x ∈ B.cells := by
    intro j
    by_cases hj : j = 2
    · subst j
      have h := hB 2
      cases hs : s 2 <;> simp [x, hs] <;> omega
    · exact ⟨by simp [x, Function.update_of_ne hj], by simpa [x, Function.update_of_ne hj] using hB j⟩
  have hNo : x ∉ core.cells := by
    intro h
    have hC := h 2
    have hUp := shell.transverse 2 hAxis.symm (some true)
    have hDown := shell.transverse 2 hAxis.symm (some false)
    change g ≤ B.upper 2 - core.upper 2 at hUp
    change g ≤ core.lower 2 - B.lower 2 at hDown
    cases hs : s 2 <;> simp [x, hs] at hC <;> omega
  refine ⟨x, ⟨hx, hNo⟩, 2, ?_, ?_⟩
  · cases hs : s 2 <;>
      simp [x, B, nativeExitArm, nativeArmRoofOutward, openCornerBox, hAxis.symm, hs]; omega
  · intro j hj
    simp [nativeArmRoofOutward, Function.update_of_ne hj]

end ContinuousRectangleTilings

end

/-! Restore the native arm sleeves while preserving the far outlet cell. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem nativeExitArm_endpoints_mem_rawLevels
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (axis : Fin 3) (hAxis : axis ≠ 2) (j : Fin 3) :
    (nativeExitArm a s f L axis).lower j ∈ nativeRawPhysicalLevels a s f L j ∧
      (nativeExitArm a s f L axis).upper j ∈ nativeRawPhysicalLevels a s f L j := by
  let lo : ℤ := if j = axis then (if axis = 0 then (f 0 : ℤ) else L 1) else 0
  let hi : ℤ := if j = axis then (openCornerReach f L axis : ℤ) else f j
  have hKind (k : Fin 3) (hk : k ≠ 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp_all
  have hl : lo ∈ ({0, (f j : ℤ), (L j : ℤ), (openCornerReach f L j : ℤ)} : Finset ℤ) := by
    by_cases h : j = axis
    · subst j
      rcases hKind axis hAxis with he | he <;> subst axis <;> simp [lo]
    · simp [lo, h]
  have hu : hi ∈ ({0, (f j : ℤ), (L j : ℤ), (openCornerReach f L j : ℤ)} : Finset ℤ) := by
    by_cases h : j = axis
    · subst j
      simp [hi]
    · simp [hi, h]
  have hL : physicalChartCut a s j lo ∈ nativeRawPhysicalLevels a s f L j := Finset.mem_image_of_mem _ hl
  have hU : physicalChartCut a s j hi ∈ nativeRawPhysicalLevels a s f L j := Finset.mem_image_of_mem _ hu
  cases hs : s j
  · simpa [nativeExitArm, openCornerBox, physicalChartCut, hs, lo, hi] using And.intro hL hU
  · simpa [nativeExitArm, openCornerBox, physicalChartCut, hs, lo, hi] using And.intro hU hL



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

/-! Restore the literal G shoulder while keeping the periodic collar reserved. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings

/-- The same actual contact over the G shoulder survives reservation
of a starting wrapper. The shoulder lives strictly on the original
side of the literal x level where the wrapper begins. -/
theorem FixedApertureBentExit.gRoof_mem_startingLandingExterior
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (lo hi : Site 3) (wing : ℕ) (level : ℤ)
    (hL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (hTurn : (openCornerReach f L 0 : ℤ) ≤ cut)
    (hLevel : if s 2 then level ≤ openCornerAnchor F s 2 - 1 - (f 2 : ℤ)
      else openCornerAnchor F s 2 + (f 2 : ℤ) < level) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    ∀ x, x ∈ (nativeExitArm a s f L 1).cells →
      nativeArmRoofOutward a s f x ∈ cohortCommonExterior A Finset.univ (X.startingLandingBoxes w u A wing level) := by
  intro a A x hx
  rw [X.startingLandingExterior_eq_sdiff]
  have hTurn' : (openCornerReach f L (openCornerTurnAxis 1) : ℤ) ≤ cut := by
    rwa [show openCornerTurnAxis (1 : Fin 3) = 0 by decide]
  have hOld := nativeExitArm_roof_mem_landingExterior banned .startingParked F f L s
    (fun _ : Unit => (1 : Fin 3)) (fun _ => cut) (fun _ => X) lo hi wing level
    (fun _ => (show (1 : Fin 3) ≠ 2 by decide)) hL hLo hHi (fun _ => hTurn') hLevel () x hx
  refine Finset.mem_sdiff.mpr ⟨hOld, ?_⟩
  intro hw
  have hx' := ((nativeExitArm a s f L 1).mem_finsetCells_iff x).mpr hx
  rw [nativeExitArm, mem_openCornerBox] at hx'
  have hu := (hx' 0).2
  simp only [show (0 : Fin 3) ≠ 1 by decide, if_false] at hu
  simp only [StartingColumnCollar.freeWrapper, mem_openCornerRect, nativeArmRoofOutward,
    openCornerCoordinate, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide)] at hw hu
  exact (not_lt_of_ge hw.1.1) hu

/-- Restore the actual sleeve of the one live G arm from the literal
endpoint grid around the free wrapper. The original marked cells persist. -/
theorem FixedApertureBentExit.exists_restoredStartingLandingChart_p2mProof_d742bfa0c407
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (lo hi : Site 3) (wing fat : ℕ) (level : ℤ)
    (hFat : 0 < fat) (hT : fat ≤ T) (hPad : fat ≤ pad) (hy : fat ≤ f 1)
    (hx : f 0 + fat ≤ L 0)
    (hL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (hTurn : (openCornerReach f L 0 : ℤ) ≤ cut)
    (hLevel : if s 2 then level ≤ openCornerAnchor F s 2 - 1 - (f 2 : ℤ)
      else openCornerAnchor F s 2 + (f 2 : ℤ) < level) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let box := X.startingLandingBoxes w u A wing level
    let levels := bentTrackChartLevels A box
    let full (j : Fin 3) := levels j ∪ nativeRawPhysicalLevels a s f L j
    let U := cohortCommonExterior A Finset.univ box
    let arm := nativeExitArm a s f L 1
    let sleeve := arm.finsetCells \ X.native.literalArmCore.finsetCells
    ∀ C : ExteriorFatChart fat U,
      (∀ v, (C.cell v).IsGridCell levels) →
      (∀ j x y, x ∈ full j → y ∈ full j → x < y → (fat : ℤ) ≤ y - x) →
      ∃ D : ExteriorFatChart fat (U ∪ sleeve),
        D.count ≤ C.count + 27 ∧ ∀ v : Fin C.count, ∃ t, D.cell t = C.cell v := by
  classical
  intro a A box levels full U arm sleeve C hGrid hGap
  let core := X.native.literalArmCore
  have hShell : StraightCorridorShell arm core 1 (fat : ℤ) :=
    X.literalArmShell fat (by decide) hT hPad hy hx
  have hOldDis : Disjoint U arm.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro t ht hArm
    change t ∈ cohortCommonExterior A Finset.univ (X.startingLandingBoxes w u A wing level) at ht
    rw [X.startingLandingExterior_eq_sdiff] at ht
    have hPlain := (Finset.mem_sdiff.mp ht).1
    change t ∈ (_ : Set (Site 3)) at hPlain
    rw [nativeLandingChart_remove_exact, nativeBentChart_remove_exact] at hPlain
    apply hPlain.1.2
    apply Or.inl
    change t ∈ OpenCornerExteriorMode.startingParked.nativeObstacle a s f L
    rw [OpenCornerExteriorMode.nativeObstacle_startingParked a s f L hL]
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    change t ∈ (nativeExitArm a s f L 1).finsetCells at hArm
    rw [nativeExitArm, mem_openCornerBox] at hArm
    change t ∈ (openCornerRect a s 0 (f 0) (f 1) ((L 1 : ℤ) + f 1) 0 (f 2)).finsetCells
    rw [mem_openCornerRect]
    have hY := Int.ofNat_le.mpr (hL 1)
    have h0 := hArm 0
    have h1 := hArm 1
    have h2 := hArm 2
    simp [openCornerReach, Nat.cast_add] at h0 h1 h2
    exact ⟨h0, ⟨by omega, h1.2⟩, h2⟩
  have hArm (j : Fin 3) : arm.lower j ∈ full j ∧ arm.upper j ∈ full j := by
    have h := nativeExitArm_endpoints_mem_rawLevels a s f L 1 (by decide) j
    exact ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2⟩
  have hCore (j : Fin 3) : core.lower j ∈ full j ∧ core.upper j ∈ full j := by
    by_cases hj : j = 1
    · subst j
      rw [hShell.lower_end, hShell.upper_end]
      exact hArm 1
    · let B := X.native.outerLink
      have hEq : core.lower j = B.lower j ∧ core.upper j = B.upper j := by
        cases hs : s j <;> simp [core, B, StackedPhysicalExit.literalArmCore, StackedPhysicalExit.outerLink,
          openCornerGridExitLink, openCornerBox, Nat.cast_mul, hj, hs]
      rw [hEq.1, hEq.2]
      let slot : StartingLandingIndex := Sum.inr (Sum.inl (Sum.inr ((), 0)))
      have he : box slot = B := rfl
      have hEnd (p : ℤ) (hp : p ∈ ({B.lower j, B.upper j} : Finset ℤ)) : p ∈ full j := by
        apply Finset.mem_union_left
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        exact Finset.mem_biUnion.mpr ⟨slot, Finset.mem_univ _, he.symm ▸ hp⟩
      exact ⟨hEnd _ (Finset.mem_insert_self _ _), hEnd _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  obtain ⟨D, hD, hKeep⟩ := C.attach_corridorSleeves hFat (fun _ : Unit => arm) (fun _ => core) (fun _ => 1)
    (fun _ => hShell) (fun _ => hOldDis) (by simp [Pairwise]) full
    (fun v j => ⟨Finset.mem_union_left _ (hGrid v j).1, Finset.mem_union_left _ (hGrid v j).2.1⟩)
    (fun _ => hArm) (fun _ => hCore) hGap (fun _ => by
      obtain ⟨t, ht, hStep⟩ := nativeExitArm_roofSample (by decide : (1 : Fin 3) ≠ 2)
        (Int.natCast_pos.mpr hFat) hShell
      exact ⟨t, ht, nativeArmRoofOutward a s f t,
        X.gRoof_mem_startingLandingExterior w u lo hi wing level hL hLo hHi hTurn hLevel t ht.1, hStep⟩)
  have he : (Finset.univ.biUnion fun _ : Unit => arm.finsetCells \ core.finsetCells) = sleeve := by
    ext t
    simp [sleeve, core]
  rw [← he]
  exact ⟨D, by simpa using hD, hKeep⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.FixedApertureBentExit.exists_restoredStartingLandingChart_p2mProof_d742bfa0c407 := @ContinuousRectangleTilings.FixedApertureBentExit.exists_restoredStartingLandingChart_p2mProof_d742bfa0c407
