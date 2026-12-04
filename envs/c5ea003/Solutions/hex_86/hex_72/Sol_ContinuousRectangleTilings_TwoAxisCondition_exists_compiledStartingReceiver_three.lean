-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_compiledStartingReceiver_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:49:33.694754+00:00
-- url     : https://prove2.me/submissions/88f3920e-bb5e-43b6-a72f-5c24cbc29a9a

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_83.hex_73.Def_RectangleTilingsEmittingSubwindow
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
import Definitions.hex_a3.hex_00.Def_RectangleTilingsNativeArmRoof
import Definitions.hex_f8.hex_7b.Def_RectangleTilingsStartingCollarLandingChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Theorems.hex_d1.hex_b3.Thm_ContinuousRectangleTilings_FixedApertureBentExit_exists_startingLandingFatChart
import Theorems.hex_a8.hex_bf.Thm_ContinuousRectangleTilings_StackedPhysicalExit_exists_bentTrack_detourEnvelope
import Theorems.hex_0b.hex_b1.Thm_ContinuousRectangleTilings_FixedApertureBentExit_exists_restoredStartingLandingChart
import Theorems.hex_ed.hex_8e.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveProjectedWindowOutlet_three
import Theorems.hex_36.hex_1d.Thm_ContinuousRectangleTilings_ExteriorFatChart_cell_with_wide_free_window_overlap
import Theorems.hex_2d.hex_81.Thm_ContinuousRectangleTilings_OpenCornerExteriorMode_nativeObstacle_eq_terminals_union_arms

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

/-! Jointly select private far columns after fixed-width native F/G exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton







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

/-! The common projected exterior absorbs literal outgoing receiver fragments. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes ProjectedRodExterior



namespace ExteriorReceiver

variable {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}





theorem output_subset_receivingBox (X : ExteriorReceiver P M a K gap R) :
    X.output ⊆ X.receivingBox.finsetCells := Finset.inter_subset_left









end ExteriorReceiver



end ContinuousRectangleTilings

end

/-! A positive outlet from a marked tall cell while all other chart apertures stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings



theorem HalfOpenLatticeBox.disjoint_farLayerBox (R : HalfOpenLatticeBox 3)
    (i : Fin 3) (reflected : Bool) (height : ℕ) : Disjoint R.finsetCells (R.farLayerBox i reflected height).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hr := (R.mem_finsetCells_iff x).mp hx i
  have hc := ((R.farLayerBox i reflected height).mem_finsetCells_iff x).mp hy i
  cases reflected <;> simp at hc <;> omega



attribute [local irreducible] boundedChargeSumCatalogue boxChargeCatalogueThree





end ContinuousRectangleTilings

end

/-! A rectangular projected wrapper for the two free-x collar extensions. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

variable (C : StartingColumnCollar)





theorem freeWrapper_remainder (hSame : C.extensionWidth 0 = C.extensionWidth 1) :
    C.freeWrapper.finsetCells \ ((C.extension 0).finsetCells ∪ (C.extension 1).finsetCells) =
      (C.wrapperRemainder 0).finsetCells ∪ (C.wrapperRemainder 1).finsetCells := by
  ext u
  simp [freeWrapper, wrapperRemainder, extension, mem_openCornerRect, Finset.mem_sdiff, ← hSame, Nat.cast_add]
  omega



/-- The part of the common wrapper outside the two actual extensions
has a positive projected tiling from its own periodic x interval. -/
theorem exists_positiveFreeWrapperRemainder_three {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) (M : ℕ)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M) :
    ∃ threshold : ℕ, ∀ C : StartingColumnCollar,
      C.extensionWidth 0 = C.extensionWidth 1 → M ∣ C.extensionWidth 0 →
      (∀ k j, (threshold : ℤ) ≤ (C.wrapperRemainder k).upper j - (C.wrapperRemainder k).lower j) →
      FiniteRegionTiling Q (C.freeWrapper.finsetCells \ ((C.extension 0).finsetCells ∪ (C.extension 1).finsetCells)) := by
  obtain ⟨threshold, solve⟩ := hQ.exists_periodicAxisBoxTiling_threshold_three M hM
  refine ⟨threshold, ?_⟩
  intro C hSame hPeriod hFat
  have hX (k : Fin 2) : (C.wrapperRemainder k).upper 0 - (C.wrapperRemainder k).lower 0 =
      (C.extensionWidth 0 : ℤ) := by
    fin_cases k <;> simp [wrapperRemainder, openCornerRect_width, Nat.cast_add]
  have hT (k : Fin 2) := solve (C.wrapperRemainder k) (hFat k)
    ⟨0, (hX k).symm ▸ Int.natCast_dvd_natCast.mpr hPeriod⟩
  have hd : Disjoint (C.wrapperRemainder 0).finsetCells (C.wrapperRemainder 1).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    simp [wrapperRemainder, mem_openCornerRect] at hu hv
    omega
  rw [C.freeWrapper_remainder hSame]
  exact (hT 0).union (hT 1) hd

end ContinuousRectangleTilings.StartingColumnCollar

end

/-! An actual emitting subbox from a native/coarse transverse overlap. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings





theorem emittingSubwindow_tangent (native receiver : HalfOpenLatticeBox 3) (axis : Fin 3)
    (j : Fin 3) (hj : j ≠ axis) :
    (emittingSubwindow native receiver axis).upper j - (emittingSubwindow native receiver axis).lower j =
      min (native.upper j) (receiver.upper j) - max (native.lower j) (receiver.lower j) := by
  simp only [emittingSubwindow, if_neg hj]

theorem emittingSubwindow_nested (native receiver : HalfOpenLatticeBox 3) (axis : Fin 3)
    (hNormal : native.lower axis ≤ native.upper axis)
    (hOverlap : ∀ j ≠ axis, 0 ≤ min (native.upper j) (receiver.upper j) -
      max (native.lower j) (receiver.lower j)) :
    (emittingSubwindow native receiver axis).IsNestedIn native ∧
    ∀ j ≠ axis, receiver.lower j ≤ (emittingSubwindow native receiver axis).lower j ∧
      (emittingSubwindow native receiver axis).upper j ≤ receiver.upper j := by
  constructor
  · intro j
    by_cases hj : j = axis
    · subst j
      simp only [emittingSubwindow, if_true]
      exact ⟨le_rfl, hNormal, le_rfl⟩
    · simp only [emittingSubwindow, if_neg hj]
      exact ⟨le_max_left _ _, sub_nonneg.mp (hOverlap j hj), min_le_left _ _⟩
  · intro j hj
    simp only [emittingSubwindow, if_neg hj]
    exact ⟨le_max_right _ _, min_le_right _ _⟩

/-- Choose a genuine emitting subbox after the late coarse receiver is
known. Its required tangential width is independent of native fatness. -/
theorem ExteriorFatChart.exists_emittingSubwindow {fat : ℕ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (needed : ℕ) (R window receiver : HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Bool) (hFat : 0 < fat)
    (hInside : region ⊆ R.finsetCells) (hWindowNest : window.IsNestedIn R)
    (hWindowPos : ∀ j, window.lower j < window.upper j)
    (hWindowFace : if reflected then window.lower axis = R.lower axis else window.upper axis = R.upper axis)
    (hWindow : ∀ j ≠ axis, ((A.count * needed : ℕ) : ℤ) <
      min (window.upper j) (receiver.upper j) - max (window.lower j) (receiver.lower j))
    (hFree : ∀ x ∈ window.finsetCells, (if reflected then x axis = R.lower axis
      else x axis + 1 = R.upper axis) → x ∈ region) :
    ∃ (v : Fin A.count) (S : HalfOpenLatticeBox 3),
      S.IsNestedIn (A.cell v) ∧
      (if reflected then S.lower axis = R.lower axis else S.upper axis = R.upper axis) ∧
      S.upper axis - S.lower axis = (A.cell v).upper axis - (A.cell v).lower axis ∧
      (∀ j ≠ axis, (needed : ℤ) ≤ S.upper j - S.lower j) ∧
      ∀ j ≠ axis, receiver.lower j ≤ S.lower j ∧ S.upper j ≤ receiver.upper j := by
  obtain ⟨v, hFace, hOverlap⟩ := A.cell_with_wide_free_window_overlap needed R window receiver axis reflected
    hFat hInside hWindowNest hWindowPos hWindowFace hWindow hFree
  have hOrd : (A.cell v).lower axis ≤ (A.cell v).upper axis := by
    have hh := A.width v axis
    have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
    omega
  have hOverlap0 (j : Fin 3) (hj : j ≠ axis) : 0 ≤
      min ((A.cell v).upper j) (receiver.upper j) - max ((A.cell v).lower j) (receiver.lower j) :=
    (Int.natCast_nonneg needed).trans (hOverlap j hj)
  let S := emittingSubwindow (A.cell v) receiver axis
  obtain ⟨hNested, hTangent⟩ := emittingSubwindow_nested (A.cell v) receiver axis hOrd hOverlap0
  refine ⟨v, S, hNested, ?_, ?_, ?_, hTangent⟩
  · simpa only [S, emittingSubwindow, if_true] using hFace
  · simp [S, emittingSubwindow]
  · intro j hj
    simpa only [S, emittingSubwindow_tangent _ _ _ j hj] using hOverlap j hj

end ContinuousRectangleTilings

end

/-! Discover a wide emitting source after the actual coarse receiver is known. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings



/-- The native chart has fixed early fatness and count. The late coarse
window supplies enough transverse overlap to discover an emitting
subbox, rather than assuming that a previously chosen outlet fits. -/
theorem TwoAxisCondition.exists_positiveProjectedOverlapOutlet_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ N : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {U : Finset (Site 3)} (R : HalfOpenLatticeBox 3) (A : ExteriorFatChart fat U)
        (freeWindow receiver : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool),
      A.count ≤ N → U ⊆ R.finsetCells → freeWindow.IsNestedIn R →
      (∀ j, freeWindow.lower j < freeWindow.upper j) →
      (if reflected then freeWindow.lower i = R.lower i else freeWindow.upper i = R.upper i) →
      (∀ x ∈ freeWindow.finsetCells, (if reflected then x i = R.lower i else x i + 1 = R.upper i) → x ∈ U) →
      (∀ v, (if reflected then (A.cell v).lower i = R.lower i else (A.cell v).upper i = R.upper i) →
        ((a * M + gap : ℕ) : ℤ) ≤ (A.cell v).upper i - (A.cell v).lower i) →
      (∀ j ≠ i, (((A.count * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
        min (freeWindow.upper j) (receiver.upper j) - max (freeWindow.lower j) (receiver.lower j)) →
      ∃ X : ExteriorReceiver P M a K gap R,
        X.axis = i ∧ X.reflected = reflected ∧ X.height = height ∧
        (∀ j ≠ i, receiver.lower j ≤ X.frame.frame.box.lower j ∧
          X.frame.frame.box.upper j ≤ receiver.upper j) ∧
        FiniteRegionTiling P (U ∪ X.output) ∧ finiteRegionCharge P X.output = -finiteRegionCharge P U := by
  obtain ⟨D, hD, outlet⟩ := hP.exists_positiveProjectedWindowOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, outlet⟩ := outlet M hM hDM
  refine ⟨minimum, hMin, fun a hMinA haM N => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, outlet⟩ := outlet a hMinA haM N
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hGap hHeight U R A freeWindow receiver i reflected hN hSub hFreeNest hFreePos hFreeFace
    hFree hNormalRoom hOverlap
  obtain ⟨v, S, hNested, hFace, hNormalWidth, hWidth, hTangent⟩ :=
    A.exists_emittingSubwindow (projectedOutletWindowWidth M a K gap) R freeWindow receiver i reflected
      hFat hSub hFreeNest hFreePos hFreeFace hOverlap hFree
  have hCellPos (j : Fin 3) : (A.cell v).lower j < (A.cell v).upper j := by
    have hh := A.width v j
    have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
    omega
  have hCellR : (A.cell v).IsNestedIn R := by
    intro j
    have hh := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hCellPos ((A.cell_subset v).trans hSub) j
    exact ⟨hh.1, (hCellPos j).le, hh.2⟩
  have hHostFace : if reflected then (A.cell v).lower i = R.lower i
      else (A.cell v).upper i = R.upper i := by
    have hn := hNested i
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace ⊢ <;> omega
  have hDepth : ((a * M + gap : ℕ) : ℤ) ≤ S.upper i - S.lower i := by
    rw [hNormalWidth]
    exact hNormalRoom v hHostFace
  obtain ⟨X, hSource, hAxis, hReflected, hHeightX, hFrame, hPositive, hCharge⟩ :=
    outlet gap height hGap hHeight R A v S i reflected hN hSub hCellR hNested hFace hDepth
      (fun j hj => by
        simpa only [projectedOutletWindowWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          using hWidth j hj)
  exact ⟨X, hAxis, hReflected, hHeightX, fun j hj =>
    ⟨(hTangent j hj).1.trans (hFrame j hj).1, (hFrame j hj).2.trans (hTangent j hj).2⟩,
    hPositive, hCharge⟩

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

/-! Literal far-plane endpoint gaps give every incident native cell enough depth. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.far_face_depth_of_grid {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (levels : Fin 3 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell levels)
    (R : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool) (depth : ℕ)
    (hEndGap : ∀ x ∈ levels axis, if reflected then R.lower axis < x → (depth : ℤ) ≤ x - R.lower axis
      else x < R.upper axis → (depth : ℤ) ≤ R.upper axis - x) :
    ∀ v, (if reflected then (A.cell v).lower axis = R.lower axis
      else (A.cell v).upper axis = R.upper axis) →
      (depth : ℤ) ≤ (A.cell v).upper axis - (A.cell v).lower axis := by
  intro v hFace
  have hCell := hGrid v axis
  cases reflected
  · simp only [Bool.false_eq_true, if_false] at hFace hEndGap
    have hh := hEndGap _ hCell.1 (by rw [← hFace]; exact hCell.2.2.1)
    rwa [hFace]
  · simp only [if_true] at hFace hEndGap
    have hh := hEndGap _ hCell.2.1 (by rw [← hFace]; exact hCell.2.2.1)
    rwa [hFace]

end ContinuousRectangleTilings

end

/-! Restoring interior sleeves leaves all far-face depths unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.farFaceCells_of_preserved_union
    {fat : ℤ} {U extra : Finset (Site 3)}
    (A : ExteriorFatChart fat U) (B : ExteriorFatChart fat (U ∪ extra))
    (hFat : 0 < fat) (R : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool)
    (hKeep : ∀ v : Fin A.count, ∃ w, B.cell w = A.cell v)
    (hInside : ∀ x ∈ extra, if reflected then R.lower i < x i else x i + 1 < R.upper i)
    (v : Fin B.count)
    (hFace : if reflected then (B.cell v).lower i = R.lower i else (B.cell v).upper i = R.upper i) :
    ∃ u : Fin A.count, B.cell v = A.cell u := by
  let x := Function.update (B.cell v).lower i
    (if reflected then (B.cell v).lower i else (B.cell v).upper i - 1)
  have hx : x ∈ (B.cell v).cells := by
    intro j
    have hw := B.width v j
    by_cases hj : j = i
    · subst j
      cases reflected <;> simp [x] <;> omega
    · simp only [x, Function.update_of_ne hj, le_refl, true_and]
      omega
  have hxU : x ∈ U := by
    have hu := Finset.mem_union.mp (B.cell_subset v (((B.cell v).mem_finsetCells_iff x).mpr hx))
    apply hu.resolve_right
    intro he
    have h := hInside x he
    cases reflected <;> simp [x] at h hFace <;> omega
  obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp (A.cover.symm ▸ hxU)
  obtain ⟨w, hw⟩ := hKeep u
  have hW : x ∈ (B.cell w).cells := by rw [hw]; exact ((A.cell u).mem_finsetCells_iff x).mp hu
  by_cases hv : v = w
  · exact ⟨u, hv.symm ▸ hw⟩
  · exact False.elim (Set.disjoint_left.mp (B.disjoint hv) hx hW)

theorem nativeExitArm_cells_strictly_before_farFace
    {I : Type} [Fintype I] (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (lo hi : Site 3) (axis : I → Fin 3) (core : I → HalfOpenLatticeBox 3)
    (hAxis : ∀ t, axis t ≠ 2) (hFar : (f 2 : ℤ) < hi 2) :
    let R := openCornerBox a s lo hi
    let sleeve (t : I) := (nativeExitArm a s f L (axis t)).finsetCells \ (core t).finsetCells
    ∀ x ∈ Finset.univ.biUnion sleeve,
      if s 2 then R.lower 2 < x 2 else x 2 + 1 < R.upper 2 := by
  intro R sleeve x hx
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
  have h := (Finset.mem_sdiff.mp ht).1
  rw [nativeExitArm, mem_openCornerBox] at h
  have hs := (h 2).2
  simp only [if_neg (hAxis t).symm] at hs
  cases he : s 2 <;> simp [R, openCornerBox, openCornerCoordinate, he] at hs ⊢ <;> omega

end ContinuousRectangleTilings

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

/-- The protected wrapper's x interval is disjoint from the whole
original starting obstacle, including the actual G exit arm. -/
theorem StartingColumnCollar.freeWrapper_disjoint_nativeObstacle
    (C : StartingColumnCollar) (hL : ∀ j, C.footprintWidth j ≤ C.carrierWidth j) :
    Disjoint C.freeWrapper.finsetCells
      (OpenCornerExteriorMode.startingParked.nativeObstacle C.anchor C.reflected C.footprintWidth C.carrierWidth) := by
  rw [OpenCornerExteriorMode.nativeObstacle_startingParked _ _ _ _ hL]
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_union.mp hy with hy | hy
  · simp [StartingColumnCollar.freeWrapper, openCornerArenas, mem_openCornerRect] at hx hy
    omega
  · simp [StartingColumnCollar.freeWrapper, openCornerArenas,
      OpenCornerArenas.gArena, mem_openCornerRect] at hx hy
    omega

/-- Restore the periodic remainder as a genuine disjoint positive
piece after the connected chart has reserved the whole free wrapper. -/
theorem StartingColumnCollar.restoreFreeWrapperRemainder {P : Finset (Box 3)}
    (C : StartingColumnCollar) (D U : Finset (Site 3)) (hDU : Disjoint D U)
    (hW : C.freeWrapper.finsetCells ⊆ D)
    (hCore : (C.extension 0).finsetCells ∪ (C.extension 1).finsetCells ⊆ C.freeWrapper.finsetCells)
    (hChart : FiniteRegionTiling P ((D \ C.freeWrapper.finsetCells) ∪ U))
    (hFill : FiniteRegionTiling P
      (C.freeWrapper.finsetCells \ ((C.extension 0).finsetCells ∪ (C.extension 1).finsetCells))) :
    FiniteRegionTiling P
      ((D ∪ U) \ ((C.extension 0).finsetCells ∪ (C.extension 1).finsetCells)) := by
  let W := C.freeWrapper.finsetCells
  let K := (C.extension 0).finsetCells ∪ (C.extension 1).finsetCells
  have hApart : Disjoint ((D \ W) ∪ U) (W \ K) := by
    apply Finset.disjoint_union_left.mpr
    exact ⟨Finset.sdiff_disjoint.mono_right Finset.sdiff_subset,
      hDU.symm.mono_right (Finset.sdiff_subset.trans hW)⟩
  have hExact : ((D \ W) ∪ U) ∪ (W \ K) = (D ∪ U) \ K := by
    ext x
    have hk : x ∈ K → x ∈ W := fun h => hCore h
    have hw : x ∈ W → x ∈ D := fun h => hW h
    have hu : x ∈ U → x ∉ W := fun hu hw => Finset.disjoint_left.mp hDU (hW hw) hu
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  exact hExact ▸ hChart.union hFill hApart

end ContinuousRectangleTilings

end

/-! Actual positive projected outlet with the original starting collar restored. -/
set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings

/-- Positively fill the connected native exterior and the separate
periodic part of the free-x wrapper. Only the two original-period
extension cores remain removed in that wrapper. -/
theorem TwoAxisCondition.exists_startingReceiver_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum periodicFat : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ N : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ (C : StartingColumnCollar) (domain sleeves : Finset (Site 3)) (R : HalfOpenLatticeBox 3)
        (A : ExteriorFatChart fat ((domain \ C.freeWrapper.finsetCells) ∪ sleeves))
        (freeWindow receiver : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool),
      let ext := (C.extension 0).finsetCells ∪ (C.extension 1).finsetCells
      let U := (domain \ C.freeWrapper.finsetCells) ∪ sleeves
      let V := (domain ∪ sleeves) \ ext
      C.extensionWidth 0 = C.extensionWidth 1 → (M : ℕ) ∣ C.extensionWidth 0 →
      (∀ k j, (periodicFat : ℤ) ≤ (C.wrapperRemainder k).upper j - (C.wrapperRemainder k).lower j) →
      C.freeWrapper.finsetCells ⊆ domain → ext ⊆ C.freeWrapper.finsetCells →
      Disjoint domain sleeves → domain ⊆ R.finsetCells → sleeves ⊆ R.finsetCells →
      A.count ≤ N → freeWindow.IsNestedIn R →
      (∀ j, freeWindow.lower j < freeWindow.upper j) →
      (if reflected then freeWindow.lower i = R.lower i else freeWindow.upper i = R.upper i) →
      (∀ x ∈ freeWindow.finsetCells, (if reflected then x i = R.lower i else x i + 1 = R.upper i) → x ∈ U) →
      (∀ v, (if reflected then (A.cell v).lower i = R.lower i else (A.cell v).upper i = R.upper i) →
        ((a * M + gap : ℕ) : ℤ) ≤ (A.cell v).upper i - (A.cell v).lower i) →
      (∀ j ≠ i, (((A.count * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
        min (freeWindow.upper j) (receiver.upper j) - max (freeWindow.lower j) (receiver.lower j)) →
      ∃ X : ExteriorReceiver P M a K gap R,
        X.axis = i ∧ X.reflected = reflected ∧ X.height = height ∧
        (∀ j ≠ i, receiver.lower j ≤ X.frame.frame.box.lower j ∧
          X.frame.frame.box.upper j ≤ receiver.upper j) ∧
        FiniteRegionTiling P (V ∪ X.output) ∧ finiteRegionCharge P X.output = -finiteRegionCharge P V := by
  obtain ⟨D, hD, solve⟩ := hP.exists_positiveProjectedOverlapOutlet_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve M hM hDM
  obtain ⟨periodicFat, periodicFill⟩ := StartingColumnCollar.exists_positiveFreeWrapperRemainder_three hP M hM
  refine ⟨minimum, periodicFat, hMin, fun a ha haM N => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ := solve a ha haM N
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hg hh C domain sleeves R A freeWindow receiver i reflected ext U V hSame hPeriod hWidth
    hW hCore hDisjoint hDom hSleeve hCount hNest hPos hFace hFree hDepth hOverlap
  have hUR : U ⊆ R.finsetCells := Finset.union_subset (Finset.sdiff_subset.trans hDom) hSleeve
  obtain ⟨X, hAxis, hReflected, hHeight, hWindow, hFill, _⟩ := solve gap height hg hh R A freeWindow receiver
    i reflected hCount hUR hNest hPos hFace hFree hDepth hOverlap
  have hFillW := periodicFill C hSame hPeriod hWidth
  have hDisjX : Disjoint R.finsetCells X.output := by
    apply Disjoint.mono_right X.output_subset_receivingBox
    exact R.disjoint_farLayerBox X.axis X.reflected X.height
  have hDS : Disjoint domain (sleeves ∪ X.output) :=
    Finset.disjoint_union_right.mpr ⟨hDisjoint, hDisjX.mono_left hDom⟩
  have hT : FiniteRegionTiling P ((domain \ C.freeWrapper.finsetCells) ∪ (sleeves ∪ X.output)) := by
    simpa only [U, Finset.union_assoc] using hFill
  have hCombined := C.restoreFreeWrapperRemainder domain (sleeves ∪ X.output) hDS hW hCore hT hFillW
  have hSep : Disjoint V X.output := hDisjX.mono_left
    (Finset.sdiff_subset.trans (Finset.union_subset hDom hSleeve))
  have hSepCore : Disjoint ext X.output := hDisjX.mono_left (hCore.trans (hW.trans hDom))
  have hEq : (domain ∪ (sleeves ∪ X.output)) \ ext = V ∪ X.output := by
    rw [← Finset.union_assoc, Finset.union_sdiff_distrib]
    rw [Finset.sdiff_eq_self_iff_disjoint.mpr hSepCore.symm]
  have hFinal : FiniteRegionTiling P (V ∪ X.output) := by rw [← hEq]; exact hCombined
  have hCharge := finiteRegionCharge_union P V X.output hSep
  rw [hFinal.charge_eq_zero] at hCharge
  exact ⟨X, hAxis, hReflected, hHeight, hWindow, hFinal, by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hCharge.symm⟩

end ContinuousRectangleTilings

end

/-! The starting wrapper occupies the actual original native exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem StartingColumnCollar.extensions_subset_freeWrapper (C : StartingColumnCollar)
    (hSame : C.extensionWidth 0 = C.extensionWidth 1) :
    (C.extension 0).finsetCells ∪ (C.extension 1).finsetCells ⊆ C.freeWrapper.finsetCells := by
  intro x hx
  have hy := Int.natCast_nonneg (C.collarWidth 0)
  have hz := Int.natCast_nonneg (C.collarWidth 1)
  simp [StartingColumnCollar.extension, StartingColumnCollar.freeWrapper, mem_openCornerRect, ← hSame, Nat.cast_add] at hx ⊢
  omega

/-- The extra rectangular wrapper lies in the original landing exterior.
Its x position avoids the raw node, its y endpoint avoids the native
track and delivery, and its z endpoint avoids the widened room. -/
theorem FixedApertureBentExit.freeWrapper_subset_originalNativeDomain
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (lo hi : Site 3) (wing : ℕ) (level : ℤ)
    (hT : 0 < T) (hL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hY : f 1 + w 0 ≤ L 1)
    (hHi : ∀ j, ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) ≤ hi j)
    (hLevel : if s 2 then level + (f 2 : ℤ) + w 1 ≤ openCornerAnchor F s 2
      else openCornerAnchor F s 2 + (f 2 : ℤ) + w 1 ≤ level) :
    let a := openCornerAnchor F s
    let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
    let A := openCornerBox a s lo hi
    let box := nativeLandingChartBoxes .startingParked F A f L s (fun _ : Unit => (1 : Fin 3))
      (fun _ => X.native) (fun _ => X.far) wing level
    (C.freeWrapper.finsetCells) ⊆ cohortCommonExterior A Finset.univ box := by
  intro a C A box x hx
  have hxyz := hx
  simp only [C, StartingColumnCollar.freeWrapper, mem_openCornerRect] at hxyz
  have hCoord (j : Fin 3) : 0 ≤ openCornerCoordinate a s x j ∧
      openCornerCoordinate a s x j < ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) := by
    fin_cases j
    · exact ⟨(Int.natCast_nonneg _).trans hxyz.1.1, hxyz.1.2⟩
    · exact hxyz.2.1
    · exact hxyz.2.2
  have hA : x ∈ A.cells := (A.mem_finsetCells_iff x).mp
    ((mem_openCornerBox a s lo hi x).mpr (fun j => ⟨(hLo j).trans (hCoord j).1, (hCoord j).2.trans_le (hHi j)⟩))
  have hBeforeY := hxyz.2.1.2.trans_le (Int.ofNat_le.mpr hY)
  have hTurn : openCornerTurnAxis (1 : Fin 3) = 0 := by decide
  have hSame (k : Fin 3) (hk : k ≠ 0) : X.far k = X.native.site k := X.same k (by rwa [hTurn])
  obtain ⟨B, _, hPlane, _, _, hTrack, _⟩ :=
    X.native.exists_bentTrack_detourEnvelope X.far 0 (by decide) (by decide) (by decide) hSame hT
  change x ∈ (cohortCommonExterior A Finset.univ box : Set (Site 3))
  change x ∈ (cohortCommonExterior A Finset.univ (nativeLandingChartBoxes .startingParked F A f L s
    (fun _ : Unit => (1 : Fin 3)) (fun _ => X.native) (fun _ => X.far) wing level) : Set (Site 3))
  rw [nativeLandingChart_remove_exact, nativeBentChart_remove_exact]
  refine ⟨⟨hA, ?_⟩, ?_⟩
  · rintro (hn | ⟨_, ht⟩)
    · exact Finset.disjoint_left.mp (C.freeWrapper_disjoint_nativeObstacle hL) hx hn
    · rw [hTurn] at ht
      have hy := hTrack ht 1
      have hf := Int.natCast_nonneg (f 1)
      cases hs : s 1 <;>
        simp [a, openCornerCoordinate, openCornerReach, physicalChartCut, hs, Nat.cast_add] at hBeforeY hPlane <;>
        omega
  · rintro ⟨_, hl | hc⟩
    · have hz := hl 2
      have hw := hxyz.2.2.2
      cases hs : s 2 <;>
        simp [a, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, openCornerCoordinate, hs, Nat.cast_add] at hz hw hLevel <;>
        omega
    · have hy := hc 1
      have hOut := X.farRoom_outward_near (by decide : (1 : Fin 3) ≠ 2) 1 (by decide)
      have hf := Int.natCast_nonneg (f 1)
      have hSpan := Int.natCast_nonneg X.native.span
      have ht := Int.natCast_nonneg T
      cases hs : s 1 <;>
        simp [a, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, placedGridCore, placedGridRoom,
          openCornerCoordinate, openCornerReach, hs, Nat.cast_add] at hy hOut hBeforeY <;> omega

end ContinuousRectangleTilings

end

/-! Boundary-correct addition of the three periodic collar endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

/-- The aligned wrapper adds at most one cut value in each direction.
The other endpoint is an original raw footprint or anchor level. -/
theorem StartingColumnCollar.freeWrapper_endpoint_cases (C : StartingColumnCollar) (j : Fin 3) :
    let delta := (![C.extensionWidth 0, C.collarWidth 0, C.collarWidth 1] : Fin 3 → ℕ) j
    let p := physicalChartCut C.anchor C.reflected j ((C.footprintWidth j : ℤ) + delta)
    let raw := nativeRawPhysicalLevels C.anchor C.reflected C.footprintWidth C.carrierWidth j
    (C.freeWrapper.lower j = p ∨ C.freeWrapper.lower j ∈ raw) ∧
      (C.freeWrapper.upper j = p ∨ C.freeWrapper.upper j ∈ raw) := by
  intro delta p raw
  have hZero : physicalChartCut C.anchor C.reflected j 0 ∈ raw :=
    Finset.mem_image_of_mem _ (by simp)
  have hf : physicalChartCut C.anchor C.reflected j (C.footprintWidth j) ∈ raw :=
    Finset.mem_image_of_mem _ (by simp)
  cases hs : C.reflected j <;> fin_cases j <;>
    simp [StartingColumnCollar.freeWrapper, openCornerRect, openCornerBox, physicalChartCut,
      Nat.cast_add, p, delta] at hZero hf ⊢ <;> simp_all

/-- Once the three collar widths avoid the actual finite native levels,
the entire wrapped landing grid retains the original fat separation. -/
theorem FixedApertureBentExit.startingLandingLevels_gap
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (A : HalfOpenLatticeBox 3) (wing fat : ℕ) (level : ℤ) :
    let a := openCornerAnchor F s
    let plain := nativeLandingChartBoxes .startingParked F A f L s (fun _ : Unit => (1 : Fin 3))
      (fun _ => X.native) (fun _ => X.far) wing level
    let raw (j : Fin 3) := nativeRawPhysicalLevels a s f L j
    let old (j : Fin 3) := bentTrackChartLevels A plain j ∪ raw j
    let next (j : Fin 3) := bentTrackChartLevels A (X.startingLandingBoxes w u A wing level) j ∪ raw j
    let delta (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
    (∀ j x y, x ∈ old j → y ∈ old j → x < y → (fat : ℤ) ≤ y - x) →
    (∀ j p, p ∈ old j → (fat : ℤ) < |physicalChartCut a s j ((f j : ℤ) + delta j) - p|) →
    ∀ j x y, x ∈ next j → y ∈ next j → x < y → (fat : ℤ) ≤ y - x := by
  classical
  intro a plain raw old next delta hOld hGap
  let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
  let top (j : Fin 3) := physicalChartCut a s j ((f j : ℤ) + delta j)
  have hP (j : Fin 3) (p : ℤ) (hp : p ∈ next j) : p = top j ∨ p ∈ old j := by
    rcases Finset.mem_union.mp hp with h | h
    · simp only [bentTrackChartLevels, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_singleton] at h
      have hEnds := C.freeWrapper_endpoint_cases j
      rcases h with rfl | rfl | ⟨i, h⟩
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · cases i with
        | inl i =>
          change p = C.freeWrapper.lower j ∨ p = C.freeWrapper.upper j at h
          rcases h with rfl | rfl
          · exact hEnds.1.imp_right (Finset.mem_union_right _)
          · exact hEnds.2.imp_right (Finset.mem_union_right _)
        | inr i =>
          apply Or.inr
          apply Finset.mem_union_left
          apply Finset.mem_insert_of_mem
          apply Finset.mem_insert_of_mem
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa only [Finset.mem_insert, Finset.mem_singleton] using h⟩
    · exact Or.inr (Finset.mem_union_right _ h)
  intro j x y hx hy hlt
  rcases hP j x hx with hx | hx <;> rcases hP j y hy with hy | hy
  · omega
  · subst x
    have h := hGap j y hy
    change (fat : ℤ) < |top j - y| at h
    rw [abs_of_nonpos (by omega)] at h
    omega
  · subst y
    have h := hGap j x hx
    change (fat : ℤ) < |top j - x| at h
    rw [abs_of_nonneg (by omega)] at h
    omega
  · exact hOld j x y hx hy hlt

end ContinuousRectangleTilings

end

/-! Compile the literal projected starting node through its assigned outer receiver face. -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- A fixed-size native chart is built from the actual starting-node
geometry. The original G shoulder and both face collars are accounted
for before exporting the remaining projected charge. -/
theorem TwoAxisCondition.exists_compiledStartingReceiver_three_p2mProof_5459022afd9b
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum periodicFat : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
        {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
        {s : Fin 3 → Bool} {cut : ℤ}
        (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
        (w u : Fin 2 → ℕ) (lo hi : Site 3) (wing : ℕ) (level : ℤ)
        (freeWindow receiver : HalfOpenLatticeBox 3),
      let anchor := openCornerAnchor F s
      let C : StartingColumnCollar := ⟨anchor, s, f, L, w, u⟩
      let R := openCornerBox anchor s lo hi
      let box := X.startingLandingBoxes w u R wing level
      let levels := bentTrackChartLevels R box
      let U := cohortCommonExterior R Finset.univ box
      let plain := nativeLandingChartBoxes .startingParked F R f L s (fun _ : Unit => (1 : Fin 3))
        (fun _ => X.native) (fun _ => X.far) wing level
      let domain := cohortCommonExterior R Finset.univ plain
      let arm := nativeExitArm anchor s f L 1
      let sleeve := arm.finsetCells \ X.native.literalArmCore.finsetCells
      let ext := (C.extension 0).finsetCells ∪ (C.extension 1).finsetCells
      let V := (domain ∪ sleeve) \ ext
      let before := nativeBeforeLanding R (s 2) level
      let old := (OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L : Set (Site 3)) ∪
        (X.native.bentTrackCells X.far 0 : Set (Site 3))
      let raw (j : Fin 3) := nativeRawPhysicalLevels anchor s f L j
      let oldLevels (j : Fin 3) := bentTrackChartLevels R plain j ∪ raw j
      u 0 = u 1 → (M : ℕ) ∣ u 0 →
      (∀ k j, (periodicFat : ℤ) ≤ (C.wrapperRemainder k).upper j - (C.wrapperRemainder k).lower j) →
      0 < T → 0 < X.native.span → fat ≤ T → fat ≤ pad → fat ≤ f 1 → f 0 + fat ≤ L 0 →
      (∀ j, f j ≤ L j) → (∀ j, 0 < f j) → (∀ j, lo j ≤ 0) →
      (∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j) → f 1 + w 0 ≤ L 1 → f 2 + w 1 ≤ L 2 →
      (∀ j, ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) + 1 ≤ hi j) →
      (if s 2 then level + (f 2 : ℤ) + w 1 + 1 ≤ anchor 2 else anchor 2 + (f 2 : ℤ) + w 1 < level) →
      (openCornerReach f L 0 : ℤ) ≤ cut →
      (∀ k, R.lower k + 1 ≤ (placedGridRoom T X.native.site).lower k ∧
        (placedGridRoom T X.native.site).upper k + 1 ≤ R.upper k) →
      (∀ k, R.lower k + 1 ≤ (placedGridRoom T X.far).lower k ∧
        (placedGridRoom T X.far).upper k + 1 ≤ R.upper k) →
      (∀ x ∈ old, if s 2 then level + 1 ≤ x 2 else x 2 + 1 < level) →
      R.lower 2 < level → level < R.upper 2 →
      (∀ j ≠ (2 : Fin 3), R.lower j < (nativeLandingRoom R T wing X.far (s 2) level).lower j ∧
        (nativeLandingRoom R T wing X.far (s 2) level).upper j < R.upper j) →
      (placedGridRoom T X.far).IsNestedIn before →
      (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
      Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old →
      (∀ j x y, x ∈ oldLevels j → y ∈ oldLevels j → x < y → (fat : ℤ) ≤ y - x) →
      (∀ j p, p ∈ oldLevels j → (fat : ℤ) <
        |physicalChartCut anchor s j ((f j : ℤ) + (![u 0, w 0, w 1] : Fin 3 → ℕ) j) - p|) →
      (∀ x ∈ levels 2, if s 2 then R.lower 2 < x → ((a * M + gap : ℕ) : ℤ) ≤ x - R.lower 2
        else x < R.upper 2 → ((a * M + gap : ℕ) : ℤ) ≤ R.upper 2 - x) →
      (∀ t, if s 0 then R.lower 0 < (box t).lower 0 else (box t).upper 0 < R.upper 0) →
      freeWindow.IsNestedIn R → (∀ j, freeWindow.lower j < freeWindow.upper j) →
      (if s 2 then freeWindow.lower 2 = R.lower 2 else freeWindow.upper 2 = R.upper 2) →
      (∀ x ∈ freeWindow.finsetCells, (if s 2 then x 2 = R.lower 2 else x 2 + 1 = R.upper 2) → x ∈ U) →
      (∀ j ≠ (2 : Fin 3), (((((22 * 22) ^ 3 + 27) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)) <
        min (freeWindow.upper j) (receiver.upper j) - max (freeWindow.lower j) (receiver.lower j)) →
      ∃ Y : ExteriorReceiver P M a K gap R,
        Y.axis = 2 ∧ Y.reflected = s 2 ∧ Y.height = height ∧
        (∀ j ≠ (2 : Fin 3), receiver.lower j ≤ Y.frame.frame.box.lower j ∧
          Y.frame.frame.box.upper j ≤ receiver.upper j) ∧
        FiniteRegionTiling P (V ∪ Y.output) ∧ finiteRegionCharge P Y.output = -finiteRegionCharge P V := by
  obtain ⟨D, hD, solve⟩ := hP.exists_startingReceiver_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, periodicFat, hMin, solve⟩ := solve M hM hDM
  refine ⟨minimum, periodicFat, hMin, fun a ha haM => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, solve⟩ := solve a ha haM ((22 * 22) ^ 3 + 27)
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap height hg hh J _ banned T pad minSpan turnMargin extra F f L s cut X w u lo hi wing level freeWindow receiver
    anchor C R box levels U plain domain arm sleeve ext V before old raw oldLevels hSame hPeriod hPeriodFat
    hT hSpan hFatT hPad hy hx hL hf hLo hHi hY hZ hW hLevel hTurn hNative hFar hBand hCutL hCutU hSide
    hRoom hDepth hSafe hOldGrid hAvoid hEndGap hBefore hWindow hPos hFace hFree hOverlap
  let room (j : Fin 3) := if j = 2 then a * M + gap else 0
  have hWide (j : Fin 3) (x : ℤ) (hp : x ∈ levels j) :
      if s j then R.lower j < x → (room j : ℤ) ≤ x - R.lower j
      else x < R.upper j → (room j : ℤ) ≤ R.upper j - x := by
    by_cases hj : j = 2
    · subst j
      exact hEndGap x hp
    · cases hs : s j <;> simp only [room, if_neg hj, Nat.cast_zero, Bool.false_eq_true, if_false, if_true] <;> omega
  have hGap := X.startingLandingLevels_gap w u R wing fat level hOldGrid hAvoid
  obtain ⟨B, hCountB, hGrid, _⟩ := X.exists_startingLandingFatChart w u lo hi wing fat level
    hT hSpan hFat hL hf hLo hHi hY hZ hW hLevel room hNative hFar hBand hCutL hCutU hSide hRoom hDepth hSafe
    (fun j x y hx hy => hGap j x y (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy)) hWide hBefore
  have hLevel' : if s 2 then level ≤ anchor 2 - 1 - (f 2 : ℤ) else anchor 2 + (f 2 : ℤ) < level := by
    have hw := Int.natCast_nonneg (w 1)
    cases hs : s 2 <;> simp [hs] at hLevel ⊢ <;> omega
  obtain ⟨A, hCountA, hKeep⟩ := X.exists_restoredStartingLandingChart w u lo hi wing fat level
    hFat hFatT hPad hy hx hL hLo hHi hTurn hLevel' B hGrid hGap
  have hSubW : C.freeWrapper.finsetCells ⊆ domain := by
    have hLevel'' : if s 2 then level + (f 2 : ℤ) + w 1 ≤ anchor 2 else anchor 2 + (f 2 : ℤ) + w 1 ≤ level := by
      cases hs : s 2 <;> simp [hs] at hLevel ⊢ <;> omega
    exact X.freeWrapper_subset_originalNativeDomain w u lo hi wing level hT hL hLo hY
      (fun j => by have h := hW j; omega) hLevel''
  have hAS : Disjoint domain sleeve := by
    apply Finset.disjoint_left.mpr
    intro x hd hs
    change x ∈ (cohortCommonExterior R Finset.univ (nativeLandingChartBoxes .startingParked F R f L s
      (fun _ : Unit => (1 : Fin 3)) (fun _ => X.native) (fun _ => X.far) wing level) : Set (Site 3)) at hd
    rw [nativeLandingChart_remove_exact, nativeBentChart_remove_exact] at hd
    apply hd.1.2
    apply Or.inl
    change x ∈ OpenCornerExteriorMode.startingParked.nativeObstacle anchor s f L
    have hTag (j : Fin 3) : OpenCornerExteriorMode.startingParked.hasExit j ↔ ∃ _ : Unit, (1 : Fin 3) = j := by
      fin_cases j <;> simp [OpenCornerExteriorMode.hasExit]
    rw [OpenCornerExteriorMode.nativeObstacle_eq_terminals_union_arms .startingParked anchor s f L hL
      (fun _ : Unit => (1 : Fin 3)) hTag]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(), Finset.mem_univ _, (Finset.mem_sdiff.mp hs).1⟩)
  have hArmR : sleeve ⊆ R.finsetCells := by
    intro x h
    have hs := (Finset.mem_sdiff.mp h).1
    change x ∈ (nativeExitArm anchor s f L 1).finsetCells at hs
    rw [nativeExitArm, mem_openCornerBox] at hs
    apply (mem_openCornerBox _ _ _ _ _).mpr
    intro j
    have hh := hHi j
    have hlow := hLo j
    have hLen := Int.ofNat_le.mpr (hL j)
    have hlj := hs j
    by_cases hj : j = 1
    · subst j
      simp at hlj
      exact ⟨by omega, by omega⟩
    · simp [hj] at hlj
      have hR : f j ≤ openCornerReach f L j := by fin_cases j <;> simp [openCornerReach, hL]
      have hR' := Int.ofNat_le.mpr hR
      exact ⟨hlow.trans hlj.1, by omega⟩
  have hF2 : (f 2 : ℤ) < hi 2 := by
    have hh := hHi 2
    have hp := Int.ofNat_le.mpr (hL 2)
    simp [openCornerReach] at hh
    omega
  have hNoFace := nativeExitArm_cells_strictly_before_farFace anchor s f L lo hi
    (fun _ : Unit => (1 : Fin 3)) (fun _ => X.native.literalArmCore)
    (fun _ => (show (1 : Fin 3) ≠ 2 by decide)) hF2
  have hNoFace' : ∀ x ∈ sleeve, if s 2 then R.lower 2 < x 2 else x 2 + 1 < R.upper 2 := by
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and, exists_const, sleeve, arm] using hNoFace
  have hDeep (v : Fin A.count)
      (hv : if s 2 then (A.cell v).lower 2 = R.lower 2 else (A.cell v).upper 2 = R.upper 2) :
      ((a * M + gap : ℕ) : ℤ) ≤ (A.cell v).upper 2 - (A.cell v).lower 2 := by
    obtain ⟨q, hq⟩ := B.farFaceCells_of_preserved_union A (Int.natCast_pos.mpr hFat) R 2 (s 2) hKeep hNoFace' v hv
    rw [hq] at hv ⊢
    exact B.far_face_depth_of_grid levels hGrid R 2 (s 2) (a * M + gap) hEndGap q hv
  have hExact : U = domain \ C.freeWrapper.finsetCells := X.startingLandingExterior_eq_sdiff w u R wing level
  have hFree' (x : Site 3) (hx : x ∈ freeWindow.finsetCells)
      (hf : if s 2 then x 2 = R.lower 2 else x 2 + 1 = R.upper 2) :
      x ∈ domain \ C.freeWrapper.finsetCells := by
    rw [← hExact]
    exact hFree x hx hf
  have hNA : A.count ≤ (22 * 22) ^ 3 + 27 := by omega
  clear hKeep hCountA
  revert A hNA hDeep
  change cohortCommonExterior (openCornerBox (openCornerAnchor F s) s lo hi) Finset.univ
    (X.startingLandingBoxes w u (openCornerBox (openCornerAnchor F s) s lo hi) wing level) = _ at hExact
  rw [hExact]
  intro A hDeep hNA
  exact solve gap height hg hh C domain sleeve R A freeWindow receiver 2 (s 2)
    hSame hPeriod hPeriodFat hSubW (C.extensions_subset_freeWrapper hSame) hAS Finset.sdiff_subset hArmR
    hNA hWindow hPos hFace (fun x hx hf => Finset.mem_union_left _ (hFree' x hx hf)) hDeep
    (fun j hj => (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ hNA)).trans_lt (hOverlap j hj))

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_compiledStartingReceiver_three_p2mProof_5459022afd9b := @ContinuousRectangleTilings.TwoAxisCondition.exists_compiledStartingReceiver_three_p2mProof_5459022afd9b
