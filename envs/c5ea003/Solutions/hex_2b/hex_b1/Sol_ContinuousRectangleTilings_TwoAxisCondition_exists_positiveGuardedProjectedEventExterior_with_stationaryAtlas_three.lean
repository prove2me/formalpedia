-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveGuardedProjectedEventExterior_with_stationaryAtlas_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:06:54.977703+00:00
-- url     : https://prove2.me/submissions/7ae6385a-9bd2-4cb3-b8ba-80c0e60a8fb0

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_2f.hex_62.Def_RectangleTilingsRegularLeadCohortCore
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_ff.hex_51.Def_RectangleTilingsProjectedCornerTubeClearance
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_05.hex_50.Def_RectangleTilingsProtectedLeadPlacement
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_22.hex_c7.Def_RectangleTilingsCohortLayoutFamily
import Definitions.hex_b7.hex_a2.Def_RectangleTilingsAtlasEndpointGaps
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_02.hex_0f.Def_RectangleTilingsTwoSidedCohortAtlas
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_21.hex_fb.Def_RectangleTilingsPeriodicRodExterior
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Theorems.hex_52.hex_56.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveActualNativeProjectedExterior_of_endpoint_gaps_three

/-!
# A finite protected network of rooms and straight links

The disjoint primitive boxes have a literal inner network and a
protective shell. Matching profiles provide the face contacts, and
a finite connected room graph assembles those contacts globally.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators



namespace ProtectedNetworkLayout

variable {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g)































theorem shellPiece_subset_outer (hg : 0 < g) (p : V ⊕ E) :
    L.shellPiece p ⊆ (L.outerBox p).finsetCells :=
  (L.piece_partition hg p).2 ▸ Finset.subset_union_left































































section Finite

variable [Fintype V] [Fintype E]









theorem outerShell_eq_biUnion : L.outerShell = Finset.univ.biUnion L.shellPiece :=
  biUnion_univ_sigma _



/-- All local exclusions glue exactly. In particular the shell is the
literal finite exterior of the inner network within this arena. -/
theorem partition (hg : 0 < g) :
    Disjoint L.outerShell L.innerNetwork ∧ L.outerShell ∪ L.innerNetwork = L.arena := by
  rw [L.outerShell_eq_biUnion]
  constructor
  · apply Finset.disjoint_left.mpr
    intro u ha hb
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hb
    by_cases he : a = b
    · subst b
      exact Finset.disjoint_left.mp (L.piece_partition hg a).1 ha hb
    · exact Finset.disjoint_left.mp (L.outer_disjoint he)
        (L.shellPiece_subset_outer hg a ha) (L.innerPiece_subset_outer hg b hb)
  · ext u
    simp only [arena, innerNetwork, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · exact ⟨a, L.shellPiece_subset_outer hg a ha⟩
      · exact ⟨a, L.innerPiece_subset_outer hg a ha⟩
    · rintro ⟨a, ha⟩
      rw [← (L.piece_partition hg a).2, Finset.mem_union] at ha
      exact ha.imp (fun h => ⟨a, h⟩) (fun h => ⟨a, h⟩)







end Finite



end ProtectedNetworkLayout



end ContinuousRectangleTilings

end

/-!
# Positive pair clearance from sparse private palette indices

Use physical slot `3*color+1`. A halo of width G fits in the corresponding
three-slot block when G does not exceed one pitch. Actual global palette
separation of the halos gives the literal SeparatedBy G condition required
by the directional filler, including exchanged face/run directions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







theorem HalfOpenLatticeBox.separatedBy_zero_of_disjoint {d : ℕ} {B C : HalfOpenLatticeBox d}
    (hB : ∀ i, B.lower i < B.upper i) (hC : ∀ i, C.lower i < C.upper i)
    (hd : Disjoint B.cells C.cells) : B.SeparatedBy C 0 := by
  by_contra hn
  have hBC (i : Fin d) : C.lower i < B.upper i := by
    by_contra h
    exact hn ⟨i, Or.inl (by omega)⟩
  have hCB (i : Fin d) : B.lower i < C.upper i := by
    by_contra h
    exact hn ⟨i, Or.inr (by omega)⟩
  let z : Site d := fun i => max (B.lower i) (C.lower i)
  have hzB : z ∈ B.cells := fun i => ⟨le_max_left _ _, max_lt (hB i) (hBC i)⟩
  have hzC : z ∈ C.cells := fun i => ⟨le_max_right _ _, max_lt (hCB i) (hC i)⟩
  exact Set.disjoint_left.mp hd hzB hzC









end ContinuousRectangleTilings

end

/-! A real coarse tube keeps the native and regular nodes separated. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton









theorem nativeWideLead_disjoint_ownNodes (R : HalfOpenLatticeBox 3) (T : ℕ) (coarse : Site 3) (reflected : Bool) :
    Disjoint (nativeWideLeadTube R T coarse reflected false).cells R.cells ∧
      Disjoint (nativeWideLeadTube R T coarse reflected false).cells (placedGridRoom T coarse).cells := by
  constructor <;> apply Set.disjoint_left.mpr <;> intro x hx hy
  all_goals
    have h := hx 2
    have h' := hy 2
    cases reflected <;> simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab] at h <;> omega









end ContinuousRectangleTilings

end

/-! The exterior chart requires separation of actual endpoints. -/
set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedRodExterior





theorem EndpointGaps.of_allowed {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (box : ι → HalfOpenLatticeBox 3) (fat : ℕ) (allowed : Fin 3 → ℤ → Prop)
    (hWall : ∀ j, allowed j (B.lower j) ∧ allowed j (B.upper j))
    (hBox : ∀ p ∈ I, ∀ j, allowed j ((box p).lower j) ∧ allowed j ((box p).upper j))
    (hGap : ∀ j x y, allowed j x → allowed j y → x < y → (fat : ℤ) ≤ y - x) :
    EndpointGaps I B box fat := by
  classical
  have hAt (j : Fin 3) (z : ℤ) (hz : z ∈ endpointLevels I B box j) : allowed j z := by
    simp only [endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with rfl | rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (hWall j).1
    · exact (hWall j).2
    · exact (hBox p hp j).1
    · exact (hBox p hp j).2
  exact fun j x y hx hy hxy => hGap j x y (hAt j x hx) (hAt j y hy) hxy





end ContinuousRectangleTilings.ProjectedRodExterior

/-! Keep the ordinary coarse grid and admit compatible physical wall insets. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



namespace CommonAtlasCuts





theorem endpoint_gaps {ι : Type} {B : HalfOpenLatticeBox 3} {phase : Site 3} {mesh fat : ℕ}
    (A : CommonAtlasCuts B phase mesh fat) (I : Finset ι) (box : ι → HalfOpenLatticeBox 3)
    (hBox : ∀ p ∈ I, ∀ j, A.allowed j ((box p).lower j) ∧ A.allowed j ((box p).upper j)) :
    ProjectedRodExterior.EndpointGaps I B box fat :=
  ProjectedRodExterior.EndpointGaps.of_allowed I B box fat A.allowed
    (fun j => ⟨A.regular j _ (Or.inl rfl), A.regular j _ (Or.inr (Or.inl rfl))⟩)
    hBox A.gap

end CommonAtlasCuts







end ContinuousRectangleTilings

end

/-! Read regular tube and room cuts against literal, possibly off-phase walls. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem isCoarseAtlasCut_zero_of_mesh_or_wall (B : HalfOpenLatticeBox 3) (mesh fat : ℕ)
    (j : Fin 3) (x : ℤ) (hPhase : (mesh : ℤ) ∣ x)
    (hLo : x = B.lower j ∨ B.lower j + (fat : ℤ) ≤ x)
    (hHi : x = B.upper j ∨ x + (fat : ℤ) ≤ B.upper j) :
    IsCoarseAtlasCut B 0 mesh fat j x := by
  rcases hLo with h | hl
  · exact Or.inl h
  rcases hHi with h | hu
  · exact Or.inr (Or.inl h)
  have hm : Int.ModEq (mesh : ℤ) x ((0 : Site 3) j) := by
    apply Int.modEq_iff_dvd.mpr
    simpa using hPhase.neg_right
  exact Or.inr (Or.inr ⟨hm, hl, hu⟩)

/-- All actual room and link primitive endpoints are eligible cuts when
the rounded regular deck is strictly inside the literal ambient. -/
theorem HalfOpenLatticeBox.coarseAtlasCuts_zero_of_mesh_and_margin
    (B R : HalfOpenLatticeBox 3) (mesh fat : ℕ)
    (hWidth : ∀ j, R.lower j ≤ R.upper j)
    (hMargin : ∀ j, B.lower j + (fat : ℤ) ≤ R.lower j ∧ R.upper j + (fat : ℤ) ≤ B.upper j)
    (hPhase : ∀ j, (mesh : ℤ) ∣ R.lower j ∧ (mesh : ℤ) ∣ R.upper j) :
    ∀ j, IsCoarseAtlasCut B 0 mesh fat j (R.lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j (R.upper j) := by
  intro j
  have h := hMargin j
  have hW := hWidth j
  exact ⟨isCoarseAtlasCut_zero_of_mesh_or_wall B mesh fat j _ (hPhase j).1 (Or.inr h.1) (Or.inr (by omega)),
    isCoarseAtlasCut_zero_of_mesh_or_wall B mesh fat j _ (hPhase j).2 (Or.inr (by omega)) (Or.inr h.2)⟩

end ContinuousRectangleTilings

end

/-! The common atlas includes all actual lead endpoints without a phase assumption on the original walls. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



/-- The actual axis-two cut is inherited from the native enclosure;
the other cuts come from the strictly inward periodic regular room. -/
theorem nativeWideLeadTube_atlasCuts_zero (B R : HalfOpenLatticeBox 3)
    (mesh fat : ℕ) (q : Site 3) (side core : Bool)
    (hRoomMargin : ∀ j, B.lower j + (fat : ℤ) ≤ (placedGridRoom mesh q).lower j ∧
      (placedGridRoom mesh q).upper j + (fat : ℤ) ≤ B.upper j)
    (hNative : if side then IsCoarseAtlasCut B 0 mesh fat 2 (R.lower 2)
      else IsCoarseAtlasCut B 0 mesh fat 2 (R.upper 2)) :
    let tube := nativeWideLeadTube R mesh q side core
    ∀ j, IsCoarseAtlasCut B 0 mesh fat j (tube.lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j (tube.upper j) := by
  intro tube j
  have hNon := Int.natCast_nonneg mesh
  have hRoomCuts := B.coarseAtlasCuts_zero_of_mesh_and_margin (placedGridRoom mesh q) mesh fat
    (fun k => by simp [placedGridRoom]) hRoomMargin (placedGridRoom_meshEndpoints mesh q)
  have hCoreCuts := B.coarseAtlasCuts_zero_of_mesh_and_margin (placedGridCore mesh q) mesh fat
    (fun k => by simp [placedGridCore]; omega)
    (fun k => by
      have h := hRoomMargin k
      simp only [placedGridRoom] at h
      simp only [placedGridCore]
      omega) (placedGridCore_meshEndpoints mesh q)
  by_cases hj : j = 2
  · subst j
    cases side
    · simp only [Bool.false_eq_true, if_false] at hNative
      simpa only [tube, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab,
        Function.update_self, Bool.false_eq_true, if_false] using And.intro hNative (hRoomCuts 2).1
    · simp only [if_true] at hNative
      simpa only [tube, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab,
        Function.update_self, if_true] using And.intro (hRoomCuts 2).2 hNative
  · cases core
    · simpa only [tube, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab,
        Function.update_of_ne hj, Bool.false_eq_true, if_false] using hRoomCuts j
    · simpa only [tube, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab,
        Function.update_of_ne hj, if_true] using hCoreCuts j

end ContinuousRectangleTilings

end

/-! Literal cuts and positive lattice gaps for the regular cohort atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem HalfOpenLatticeBox.separatedBy_one_of_disjoint_rightHalo {d : ℕ}
    {A B : HalfOpenLatticeBox d} (hA : ∀ j, A.lower j < A.upper j)
    (hB : ∀ j, B.lower j < B.upper j)
    (h : Disjoint A.finsetCells (paletteHalo B 1).finsetCells) :
    A.SeparatedBy B 1 := by
  have h' : Disjoint A.cells (paletteHalo B 1).cells := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp h ((A.mem_finsetCells_iff x).mpr hx)
      (((paletteHalo B 1).mem_finsetCells_iff x).mpr hy)
  obtain ⟨j, hj | hj⟩ := HalfOpenLatticeBox.separatedBy_zero_of_disjoint hA
    (fun j => by have hj := hB j; change B.lower j - 1 < B.upper j + 1; omega) h'
  · exact ⟨j, Or.inl (by change A.upper j + 0 ≤ B.lower j - 1 at hj; omega)⟩
  · exact ⟨j, Or.inr (by change B.upper j + 1 + 0 ≤ A.lower j at hj; omega)⟩





namespace LiteralCohortTags

open PrivateCohortComb

variable {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}
  (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
  (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
    ↥(cohortCombMembers S level len start top z))
  (side : Slot S level len start top → Bool)













end LiteralCohortTags

end ContinuousRectangleTilings

end

/-! Full disjointness of actual ordinary and native tubes in the projected event atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ContinuousRectangleTilings.ProtectedNetworkLayout

open RectilinearNetworkSkeleton

variable {V E J κ σ : Type} [Fintype V] [Fintype E] {mesh : ℕ}
  (L : ProtectedNetworkLayout V E (mesh : ℤ))

private theorem finset_disjoint_to_cells {A B : HalfOpenLatticeBox 3}
    (h : Disjoint A.finsetCells B.finsetCells) : Disjoint A.cells B.cells := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp h ((A.mem_finsetCells_iff x).mpr hx) ((B.mem_finsetCells_iff x).mpr hy)

private theorem box_in_arena (p : V ⊕ E) :
    (L.outerBox p).finsetCells ⊆ L.arena := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩

theorem actualEventTubes_disjoint
    (R guard : κ → HalfOpenLatticeBox 3) (stationary : σ → HalfOpenLatticeBox 3)
    (owner : J → κ) (q : J → Site 3) (side : J → Bool)
    (hRaw : ∀ p, (R p).IsNestedIn (guard p))
    (hGuard : Pairwise fun p r => (guard p).SeparatedBy (guard r) 1)
    (hRegRaw : ∀ p, Disjoint L.arena (R p).finsetCells)
    (hRegStat : ∀ p, Disjoint L.arena (stationary p).finsetCells)
    (hLead : ∀ t, (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false).IsNestedIn (guard (owner t)))
    (hRegLead : ∀ t, Disjoint L.arena (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false).finsetCells)
    (hLeadStat : ∀ t p, Disjoint (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false).cells (stationary p).cells)
    (hLeads : Pairwise fun t u => Disjoint
      (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false).finsetCells
      (nativeWideLeadTube (R (owner u)) mesh (q u) (side u) false).finsetCells) :
    let node : (κ ⊕ σ) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim (Sum.elim R stationary) L.room
    let outer : E ⊕ J → HalfOpenLatticeBox 3 := Sum.elim L.corridor
      (fun t => nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false)
    (∀ t p, Disjoint (outer t).cells (node p).cells) ∧
      Pairwise fun t u => Disjoint (outer t).finsetCells (outer u).finsetCells := by
  intro node outer
  have nativeRaw (t : J) (p : κ) :
      Disjoint (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false).cells (R p).cells := by
    by_cases he : owner t = p
    · subst p
      exact (nativeWideLead_disjoint_ownNodes (R (owner t)) mesh (q t) (side t)).1
    · exact finset_disjoint_to_cells (((hGuard he).disjoint_finsetCells (by norm_num)).mono
        (hLead t).finsetCells_subset (hRaw p).finsetCells_subset)
  have linkIn (e : E) : (L.corridor e).finsetCells ⊆ L.arena := L.box_in_arena (.inr e)
  have roomIn (v : V) : (L.room v).finsetCells ⊆ L.arena := L.box_in_arena (.inl v)
  have linkAvoidRoom (e : E) (v : V) :
      Disjoint (L.corridor e).finsetCells (L.room v).finsetCells := by
    have h := @L.outer_disjoint (Sum.inr e) (Sum.inl v) Sum.inr_ne_inl
    simpa only [Sum.elim_inr, Sum.elim_inl] using h
  have linkAvoidLink (e d : E) (h : e ≠ d) :
      Disjoint (L.corridor e).finsetCells (L.corridor d).finsetCells := by
    have hh := @L.outer_disjoint (Sum.inr e) (Sum.inr d) (fun he => h (Sum.inr.inj he))
    simpa only [Sum.elim_inr] using hh
  refine ⟨?_, ?_⟩
  · rintro (e | t) ((p | p) | v) <;> dsimp only [outer, node, Sum.elim_inl, Sum.elim_inr]
    · exact finset_disjoint_to_cells ((hRegRaw p).mono_left (linkIn e))
    · exact finset_disjoint_to_cells ((hRegStat p).mono_left (linkIn e))
    · exact finset_disjoint_to_cells (linkAvoidRoom e v)
    · exact nativeRaw t p
    · exact hLeadStat t p
    · exact finset_disjoint_to_cells ((hRegLead t).symm.mono_right (roomIn v))
  · rintro (e | t) (d | u) hne <;> dsimp only [outer, Sum.elim_inl, Sum.elim_inr]
    · exact linkAvoidLink e d (fun he => hne (congrArg Sum.inl he))
    · exact (hRegLead u).mono_left (linkIn e)
    · exact (hRegLead t).symm.mono_right (linkIn d)
    · exact hLeads (fun he => hne (congrArg Sum.inr he))

end ContinuousRectangleTilings.ProtectedNetworkLayout

end

/-! Read the coarse atlas hypotheses directly from the actual placed regular layout. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProtectedNetworkLayout

variable {V E : Type} {mesh : ℕ}
  (L : ProtectedNetworkLayout V E (mesh : ℤ))

private theorem room_positive (hMesh : 0 < mesh) (v : V) :
    ∀ j, (L.room v).lower j < (L.room v).upper j := by
  intro j
  have hl := L.roomMargins v j (some false)
  have hc := L.roomMargins v j none
  have hu := L.roomMargins v j (some true)
  simp only [annularGridInterval] at hl hc hu
  have hp := Int.natCast_pos.mpr hMesh
  omega

private theorem corridorCore_positive (hMesh : 0 < mesh) (e : E) :
    ∀ j, (L.corridorCore e).lower j < (L.corridorCore e).upper j := by
  intro j
  have hp := Int.natCast_pos.mpr hMesh
  by_cases hj : j = L.axis e
  · rw [hj, (L.corridorShell e).lower_end, (L.corridorShell e).upper_end]
    have h := (L.corridorShell e).length
    omega
  · have h := (L.corridorShell e).transverse j hj none
    simp only [annularGridInterval] at h
    omega

private theorem roomCore_positive (hMesh : 0 < mesh) (v : V) :
    ∀ j, (L.roomCore v).lower j < (L.roomCore v).upper j := by
  intro j
  have h := L.roomMargins v j none
  simp only [annularGridInterval] at h
  have hp := Int.natCast_pos.mpr hMesh
  omega

private theorem corridor_positive (hMesh : 0 < mesh) (e : E) :
    ∀ j, (L.corridor e).lower j < (L.corridor e).upper j := by
  intro j
  have hc := L.corridorCore_positive hMesh e j
  have h := (L.corridorShell e).nested (Int.natCast_nonneg mesh) j
  omega

theorem regularAtlas_of_arena_margin [Fintype V] [Fintype E]
    (hMesh : 0 < mesh) (B : HalfOpenLatticeBox 3) (fat : ℕ)
    (hFat : 0 < fat)
    (hArena : L.arena ⊆ (⟨fun j => B.lower j + (fat : ℤ), fun j => B.upper j - (fat : ℤ)⟩ :
      HalfOpenLatticeBox 3).finsetCells)
    (hRoom : ∀ v j, ((mesh : ℤ) ∣ (L.room v).lower j) ∧ ((mesh : ℤ) ∣ (L.room v).upper j) ∧
      ((mesh : ℤ) ∣ (L.roomCore v).lower j) ∧ ((mesh : ℤ) ∣ (L.roomCore v).upper j))
    (hLink : ∀ t j, ((mesh : ℤ) ∣ (L.corridorCore t).lower j) ∧
      ((mesh : ℤ) ∣ (L.corridorCore t).upper j)) :
    (∀ v, (L.room v).IsNestedIn B ∧ (∀ j, (L.room v).lower j < (L.room v).upper j) ∧
      ProjectedRodExterior.NonspanningTwo B (L.room v) ∧
      (∀ j, IsCoarseAtlasCut B 0 mesh fat j ((L.room v).lower j) ∧
        IsCoarseAtlasCut B 0 mesh fat j ((L.room v).upper j)) ∧
      ∀ j, IsCoarseAtlasCut B 0 mesh fat j ((L.roomCore v).lower j) ∧
        IsCoarseAtlasCut B 0 mesh fat j ((L.roomCore v).upper j)) ∧
    ∀ t, (L.corridor t).IsNestedIn B ∧
      ∀ j, IsCoarseAtlasCut B 0 mesh fat j ((L.corridorCore t).lower j) ∧
        IsCoarseAtlasCut B 0 mesh fat j ((L.corridorCore t).upper j) := by
  classical
  let C : HalfOpenLatticeBox 3 := ⟨fun j => B.lower j + (fat : ℤ), fun j => B.upper j - (fat : ℤ)⟩
  have hfn := Int.natCast_nonneg fat
  have hfp := Int.natCast_pos.mpr hFat
  have roomIn (v : V) : (L.room v).finsetCells ⊆ C.finsetCells := by
    intro x hx
    apply hArena
    exact Finset.mem_biUnion.mpr ⟨Sum.inl v, Finset.mem_univ _, hx⟩
  have linkIn (t : E) : (L.corridor t).finsetCells ⊆ C.finsetCells := by
    intro x hx
    apply hArena
    exact Finset.mem_biUnion.mpr ⟨Sum.inr t, Finset.mem_univ _, hx⟩
  have fit {A : HalfOpenLatticeBox 3} (hPos : ∀ j, A.lower j < A.upper j) (hIn : A.finsetCells ⊆ C.finsetCells) :
      A.IsNestedIn B ∧ ∀ j, B.lower j + (fat : ℤ) ≤ A.lower j ∧ A.upper j + (fat : ℤ) ≤ B.upper j := by
    have h := HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset hPos hIn
    constructor
    · intro j
      obtain ⟨hl, hm, hh⟩ := h j
      change B.lower j + (fat : ℤ) ≤ A.lower j at hl
      change A.upper j ≤ B.upper j - (fat : ℤ) at hh
      exact ⟨by omega, hm, by omega⟩
    · intro j
      obtain ⟨hl, _, hh⟩ := h j
      change A.upper j ≤ B.upper j - (fat : ℤ) at hh
      exact ⟨hl, by omega⟩
  refine ⟨?_, ?_⟩
  · intro v
    have hr := fit (L.room_positive hMesh v) (roomIn v)
    have hc := fit (L.roomCore_positive hMesh v)
      (((L.roomMargins v).nested (Int.natCast_nonneg mesh)).finsetCells_subset.trans (roomIn v))
    refine ⟨hr.1, L.room_positive hMesh v, ?_,
      B.coarseAtlasCuts_zero_of_mesh_and_margin _ mesh fat (fun j => (L.room_positive hMesh v j).le)
        hr.2 (fun j => ⟨(hRoom v j).1, (hRoom v j).2.1⟩),
      B.coarseAtlasCuts_zero_of_mesh_and_margin _ mesh fat (fun j => (L.roomCore_positive hMesh v j).le)
        hc.2 (fun j => (hRoom v j).2.2)⟩
    exact ⟨0, 1, by decide, Or.inl (by have h := (hr.2 0).1; omega), Or.inl (by have h := (hr.2 1).1; omega)⟩
  · intro t
    have ht := fit (L.corridor_positive hMesh t) (linkIn t)
    have hc := fit (L.corridorCore_positive hMesh t)
      (((L.corridorShell t).nested (Int.natCast_nonneg mesh)).finsetCells_subset.trans (linkIn t))
    exact ⟨ht.1, B.coarseAtlasCuts_zero_of_mesh_and_margin _ mesh fat
      (fun j => (L.corridorCore_positive hMesh t j).le) hc.2 (hLink t)⟩

end ContinuousRectangleTilings.ProtectedNetworkLayout

end

/-! The complete projected event complement uses the actual common endpoint atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 17000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

private theorem exists_boundary_site_outside_stationary {σ : Type} [Fintype σ]
    (B : HalfOpenLatticeBox 3) (stationary : σ → HalfOpenLatticeBox 3)
    (hB : ∀ j, B.lower j < B.upper j) (hNest : ∀ p, (stationary p).IsNestedIn B)
    (hPos : ∀ p j, (stationary p).lower j < (stationary p).upper j)
    (hNonspan : ∀ p, ProjectedRodExterior.NonspanningTwo B (stationary p))
    (hPair : Pairwise fun p q => (stationary p).SeparatedBy (stationary q) 1) :
    ∃ x ∈ B.finsetCells, (∃ j, x j = B.lower j) ∧ ∀ p, x ∉ (stationary p).finsetCells := by
  classical
  by_cases h : B.lower ∈ Finset.univ.biUnion (fun p => (stationary p).finsetCells)
  · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp h
    let R := stationary p
    have hAt (j : Fin 3) : R.lower j = B.lower j :=
      le_antisymm (((R.mem_finsetCells_iff _).mp hp) j).1 (hNest p j).1
    obtain ⟨j, k, hne, hGap, _⟩ := hNonspan p
    have hFace : R.upper j < B.upper j := hGap.resolve_left (by rw [hAt j]; exact lt_irrefl _)
    let x := enclosureFaceNeighborSite R j false
    have hx := enclosureFaceNeighborSite_mem_exterior B Finset.univ stationary p (Finset.mem_univ p)
      R rfl j false (hNest p) (hPos p) hFace (fun q _ hn => hPair hn.symm)
    obtain ⟨hxB, hxAvoid⟩ := Finset.mem_sdiff.mp hx
    refine ⟨x, hxB, ⟨k, ?_⟩, fun q hq => hxAvoid (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hq⟩)⟩
    simpa only [x, enclosureFaceNeighborSite, Function.update_of_ne hne.symm] using hAt k
  · exact ⟨B.lower, (B.mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hB j⟩), ⟨0, rfl⟩,
      fun q hq => h (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hq⟩)⟩



/-- Construct the positive common projected complement. The regular
atlas comes from the actual layout. The original wall cuts are carried
by the individual native and stationary enclosures. -/
theorem TwoAxisCondition.exists_positiveGuardedProjectedEventExterior_with_stationaryAtlas_three_p2mProof_c905ef467e37
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ B ∈ Q, ∀ j, (B j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N nativeBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap height chartFat : ℕ, clearance ≤ gap → fat ≤ chartFat →
      ∀ {V E J κ σ : Type} [Fintype V] [Fintype E] [Fintype J] [Fintype κ] [Fintype σ]
        (B : HalfOpenLatticeBox 3) (R guard : κ → HalfOpenLatticeBox 3)
        (stationary : σ → HalfOpenLatticeBox 3)
        (mesh : ℕ) (_hMesh : 0 < mesh) (L : ProtectedNetworkLayout V E (mesh : ℤ))
        (owner : J → κ) (q : J → Site 3) (side : J → Bool) (remote : J → V)
        (omitted : κ → Finset (Site 3))
        (S : ∀ p, ProjectedReceiverSite Q M a K gap height (R p) (omitted p)),
      let tube (t : J) := nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false
      let lead (t : J) := nativeWideLeadTube (R (owner t)) mesh (q t) (side t) true
      let saved := (Finset.univ.biUnion fun p => (stationary p).finsetCells) ∪
        (L.innerNetwork ∪ Finset.univ.biUnion (fun t => (lead t).finsetCells))
      let n := 2 * (Fintype.card κ + Fintype.card σ + Fintype.card V + (Fintype.card E + Fintype.card J) +
        Fintype.card V) + 2
      chartFat ≤ mesh →
      (∀ p j, IsCoarseAtlasCut B 0 mesh chartFat j ((R p).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((R p).upper j)) →
      StationaryAtlasCuts B 0 mesh chartFat stationary →
      (∀ p, (R p).IsNestedIn (guard p)) → (∀ p, (guard p).IsNestedIn B) →
      (∀ p, (stationary p).IsNestedIn B) →
      (∀ p j, (R p).lower j < (R p).upper j) →
      (∀ p j, (stationary p).lower j < (stationary p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (R p)) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (stationary p)) →
      (Pairwise fun p r => (guard p).SeparatedBy (guard r) 1) →
      (Pairwise fun p r => (stationary p).SeparatedBy (stationary r) 1) →
      (∀ p r, (R p).SeparatedBy (stationary r) 1) →
      (L.arena ⊆ (⟨fun j => B.lower j + (chartFat : ℤ), fun j => B.upper j - (chartFat : ℤ)⟩ :
          HalfOpenLatticeBox 3).finsetCells) →
      (∀ v j, ((mesh : ℤ) ∣ (L.room v).lower j) ∧ ((mesh : ℤ) ∣ (L.room v).upper j) ∧
        ((mesh : ℤ) ∣ (L.roomCore v).lower j) ∧ ((mesh : ℤ) ∣ (L.roomCore v).upper j)) →
      (∀ e j, ((mesh : ℤ) ∣ (L.corridorCore e).lower j) ∧ ((mesh : ℤ) ∣ (L.corridorCore e).upper j)) →
      (∀ p, Disjoint L.arena (paletteHalo (R p) 1).finsetCells) →
      (∀ p, Disjoint L.arena (paletteHalo (stationary p) 1).finsetCells) →
      (Pairwise fun v u => (L.room v).SeparatedBy (L.room u) (mesh : ℤ)) →
      (∀ t, (S (owner t)).axis = 2 ∧ (S (owner t)).side = side t) →
      (∀ t, L.room (remote t) = placedGridRoom mesh (q t) ∧ L.roomCore (remote t) = placedGridCore mesh (q t)) →
      (∀ t j, j ≠ (2 : Fin 3) → (R (owner t)).lower j ≤ (placedGridRoom mesh (q t)).lower j ∧
        (placedGridRoom mesh (q t)).upper j ≤ (R (owner t)).upper j) →
      (∀ t, (mesh : ℤ) ≤ (nativeWideLeadEnds (R (owner t)) mesh (q t) (side t)).2 -
        (nativeWideLeadEnds (R (owner t)) mesh (q t) (side t)).1) →
      (∀ t, (tube t).IsNestedIn (guard (owner t))) →
      (∀ t, Disjoint L.arena (tube t).finsetCells) →
      (∀ t p, Disjoint (tube t).cells (stationary p).cells) →
      (Pairwise fun t u => Disjoint (tube t).finsetCells (tube u).finsetCells) →
      (Nonempty κ ∨ (∀ j, B.lower j < B.upper j)) →
      (n * n) ^ 3 + 26 * Fintype.card V ≤ N → Fintype.card κ ≤ nativeBound →
      (∀ p, omitted p ⊆ (R p).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((a * M + gap : ℕ) : ℤ))) →
      (height : ℤ) ≤ chartFat → (∀ p, (S p).required < chartFat) →
      (∀ p, if (S p).side then B.lower (S p).axis < (R p).lower (S p).axis
        else (R p).upper (S p).axis < B.upper (S p).axis) →
      finiteRegionCharge Q (B.finsetCells \ (saved ∪ Finset.univ.biUnion omitted)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (saved ∪ Finset.univ.biUnion omitted)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hQ.exists_positiveActualNativeProjectedExterior_of_endpoint_gaps_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N nativeBound ha => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill a K N nativeBound ha
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap height chartFat hG hF V E J κ σ _ _ _ _ _ B R guard stationary mesh hMesh L owner q side remote omitted S
    tube lead saved n hMeshFat hRCut hSCut hRaw hGuardIn hStatIn hRP hSP hRNonspan hSNonspan hGuard
    hSS hRS hArena hRoomDiv hLinkDiv hRHalo hSHalo hRooms hOwn hRemote hFit hLength hTubeIn hLeadApart hLeadStat
    hLeadPair hLive hCount hNativeCount hOmit hSep hHeight hRequired hFar hZero
  have hAtlasFat : 0 < chartFat := hFat.trans_le hF
  obtain ⟨hRoom, hLink⟩ := L.regularAtlas_of_arena_margin hMesh B chartFat hAtlasFat hArena hRoomDiv hLinkDiv
  have hrawB (p : κ) : (R p).IsNestedIn B := fun j =>
    ⟨(hGuardIn p j).1.trans (hRaw p j).1, (hRaw p j).2.1, (hRaw p j).2.2.trans (hGuardIn p j).2.2⟩
  have hleadB (t : J) : (tube t).IsNestedIn B := fun j =>
    ⟨(hGuardIn (owner t) j).1.trans (hTubeIn t j).1, (hTubeIn t j).2.1,
      (hTubeIn t j).2.2.trans (hGuardIn (owner t) j).2.2⟩
  have roomIn (v : V) : (L.room v).finsetCells ⊆ L.arena :=
    fun _ h => Finset.mem_biUnion.mpr ⟨Sum.inl v, Finset.mem_univ _, h⟩
  have insideHalo (A : HalfOpenLatticeBox 3) : A.finsetCells ⊆ (paletteHalo A 1).finsetCells := by
    intro x hx
    have h := (A.mem_finsetCells_iff x).mp hx
    apply ((paletteHalo A 1).mem_finsetCells_iff x).mpr
    intro j
    have hh := h j
    change A.lower j - 1 ≤ x j ∧ x j < A.upper j + 1
    omega
  have hRegRaw (p : κ) : Disjoint L.arena (R p).finsetCells := (hRHalo p).mono_right (insideHalo (R p))
  have hRegStat (p : σ) : Disjoint L.arena (stationary p).finsetCells := (hSHalo p).mono_right (insideHalo (stationary p))
  obtain ⟨hTubeNode, hTubePair⟩ := L.actualEventTubes_disjoint R guard stationary owner q side hRaw hGuard
    hRegRaw hRegStat hTubeIn hLeadApart hLeadStat hLeadPair
  let node : (κ ⊕ σ) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim (Sum.elim R stationary) L.room
  have hNodes : Pairwise fun p r => (node p).SeparatedBy (node r) 1 := by
    have hA (v : V) (p : κ) : (L.room v).SeparatedBy (R p) 1 :=
      HalfOpenLatticeBox.separatedBy_one_of_disjoint_rightHalo (hRoom v).2.1 (hRP p)
        ((hRHalo p).mono_left (roomIn v))
    have hB (v : V) (p : σ) : (L.room v).SeparatedBy (stationary p) 1 :=
      HalfOpenLatticeBox.separatedBy_one_of_disjoint_rightHalo (hRoom v).2.1 (hSP p)
        ((hSHalo p).mono_left (roomIn v))
    rintro ((p | p) | v) ((r | r) | u) hn <;> dsimp only [node, Sum.elim_inl, Sum.elim_inr]
    · have hd : (guard p).SeparatedBy (guard r) 1 :=
        hGuard (fun h => hn (congrArg (fun x => Sum.inl (Sum.inl x)) h))
      have hl : (R p).SeparatedBy (guard r) 1 :=
        HalfOpenLatticeBox.SeparatedBy.mono_endpoints hd (fun j => ⟨(hRaw p j).1, (hRaw p j).2.2⟩)
      exact HalfOpenLatticeBox.SeparatedBy.symm
        (HalfOpenLatticeBox.SeparatedBy.mono_endpoints hl.symm (fun j => ⟨(hRaw r j).1, (hRaw r j).2.2⟩))
    · exact hRS p r
    · exact (hA u p).symm
    · exact (hRS r p).symm
    · exact hSS (fun h => hn (congrArg (fun x => Sum.inl (Sum.inr x)) h))
    · exact (hB u p).symm
    · exact hA v r
    · exact hB v r
    · obtain ⟨j, h⟩ := hRooms (fun e => hn (congrArg Sum.inr e))
      have hm : (1 : ℤ) ≤ mesh := Int.ofNat_le.mpr hMesh
      exact ⟨j, h.imp (fun h => by omega) (fun h => by omega)⟩
  have hLCut (t : J) (j : Fin 3) :
      IsCoarseAtlasCut B 0 mesh chartFat j ((lead t).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((lead t).upper j) := by
    apply nativeWideLeadTube_atlasCuts_zero B (R (owner t)) mesh chartFat (q t) (side t) true
    · intro k
      -- Strict margins of the actual placed room are obtained from the arena itself.
      have h := HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
        (D := placedGridRoom mesh (q t)) (B := (⟨fun j => B.lower j + (chartFat : ℤ),
          fun j => B.upper j - (chartFat : ℤ)⟩ : HalfOpenLatticeBox 3))
        (by rw [← (hRemote t).1]; exact (hRoom (remote t)).2.1)
        (by rw [← (hRemote t).1]; exact (roomIn (remote t)).trans hArena) k
      exact ⟨h.1, by have hh := h.2.2; change (placedGridRoom mesh (q t)).upper k ≤ B.upper k - (chartFat : ℤ) at hh; omega⟩
    · cases hs : side t
      · simpa [hs] using (hRCut (owner t) 2).2
      · simpa [hs] using (hRCut (owner t) 2).1
  have hNestNode (p : (κ ⊕ σ) ⊕ V) : (node p).IsNestedIn B := by
    rcases p with (p | p) | v
    · exact hrawB p
    · exact hStatIn p
    · exact (hRoom v).1
  have hPosNode (p : (κ ⊕ σ) ⊕ V) (j : Fin 3) : (node p).lower j < (node p).upper j := by
    rcases p with (p | p) | v
    · exact hRP p j
    · exact hSP p j
    · exact (hRoom v).2.1 j
  have hNonspanNode (p : (κ ⊕ σ) ⊕ V) : ProjectedRodExterior.NonspanningTwo B (node p) := by
    rcases p with (p | p) | v
    · exact hRNonspan p
    · exact hSNonspan p
    · exact (hRoom v).2.2.1
  have hROut (p : κ) : (R p).finsetCells ⊆ B.finsetCells \ saved := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨(hrawB p).finsetCells_subset hx, ?_⟩
    rintro h
    rcases Finset.mem_union.mp h with hs | hl
    · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hs
      exact Finset.disjoint_left.mp ((hRS p r).disjoint_finsetCells (by norm_num)) hx hr
    · rcases Finset.mem_union.mp hl with hL | hN
      · have hSub : L.innerNetwork ⊆ L.arena := by
          rw [← (L.partition (Int.natCast_pos.mpr hMesh)).2]
          exact Finset.subset_union_right
        exact Finset.disjoint_left.mp (hRegRaw p) (hSub hL) hx
      · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hN
        have hShell := nativeWideLead_shell (R (owner t)) mesh (q t) (side t) (hLength t)
        have hxT := (hShell.nested (Int.natCast_nonneg mesh)).finsetCells_subset ht
        exact Set.disjoint_left.mp (hTubeNode (Sum.inr t) (Sum.inl (Sum.inl p)))
          (((tube t).mem_finsetCells_iff x).mp hxT) (((R p).mem_finsetCells_iff x).mp hx)
  have hBackground : Nonempty κ ∨
      (B.finsetCells \ (Finset.univ.biUnion (fun i => (node i).finsetCells) ∪
        Finset.univ.biUnion (fun e : E ⊕ J => (e.elim L.corridorCore lead).finsetCells))).Nonempty := by
    by_cases hNative : Nonempty κ
    · exact Or.inl hNative
    have hB := hLive.resolve_left hNative
    letI : IsEmpty κ := not_nonempty_iff.mp hNative
    obtain ⟨x, hx, ⟨j, hj⟩, hStat⟩ := exists_boundary_site_outside_stationary B stationary hB hStatIn hSP hSNonspan hSS
    have hOuter : x ∉ L.arena := by
      intro hxL
      have h := ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp (hArena hxL)) j
      change B.lower j + (chartFat : ℤ) ≤ x j ∧ x j < B.upper j - (chartFat : ℤ) at h
      have hp := Int.natCast_pos.mpr hAtlasFat
      omega
    refine Or.inr ⟨x, Finset.mem_sdiff.mpr ⟨hx, ?_⟩⟩
    rintro hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
      rcases p with (p | p) | v
      · exact isEmptyElim p
      · exact hStat p hp
      · exact hOuter (roomIn v hp)
    · obtain ⟨e | t, _, h⟩ := Finset.mem_biUnion.mp hu
      · have hc := ((L.corridorShell e).nested (Int.natCast_nonneg mesh)).finsetCells_subset h
        exact hOuter (Finset.mem_biUnion.mpr ⟨Sum.inr e, Finset.mem_univ _, hc⟩)
      · exact isEmptyElim (owner t)
  refine fill gap height chartFat hG hF B R stationary mesh hMesh L owner q side remote omitted S hMeshFat
    ?_ hNestNode hPosNode hNonspanNode hNodes hOwn hRemote hFit hLength ?_ hTubeNode hTubePair hBackground
    hCount hNativeCount hROut hOmit hSep hHeight hRequired hFar hZero
  · obtain ⟨A, hStat⟩ := hSCut
    apply A.endpoint_gaps
    rintro ((((p | p) | v) | (e | t)) | v) _ j
    · exact ⟨A.regular _ _ (hRCut p j).1, A.regular _ _ (hRCut p j).2⟩
    · exact hStat p j
    · exact ⟨A.regular _ _ ((hRoom v).2.2.2.1 j).1, A.regular _ _ ((hRoom v).2.2.2.1 j).2⟩
    · exact ⟨A.regular _ _ ((hLink e).2 j).1, A.regular _ _ ((hLink e).2 j).2⟩
    · exact ⟨A.regular _ _ (hLCut t j).1, A.regular _ _ (hLCut t j).2⟩
    · exact ⟨A.regular _ _ ((hRoom v).2.2.2.2 j).1, A.regular _ _ ((hRoom v).2.2.2.2 j).2⟩
  · rintro (e | t)
    · exact (hLink e).1
    · exact hleadB t

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveGuardedProjectedEventExterior_with_stationaryAtlas_three_p2mProof_c905ef467e37 := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveGuardedProjectedEventExterior_with_stationaryAtlas_three_p2mProof_c905ef467e37
