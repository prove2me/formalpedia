-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveActualNativeProjectedExterior_of_endpoint_gaps_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:00:51.62685+00:00
-- url     : https://prove2.me/submissions/0dcf6652-836b-47d0-9aea-25942e956d52

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_2f.hex_62.Def_RectangleTilingsRegularLeadCohortCore
import Definitions.hex_b7.hex_a2.Def_RectangleTilingsAtlasEndpointGaps
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_ff.hex_51.Def_RectangleTilingsProjectedCornerTubeClearance
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_02.hex_0f.Def_RectangleTilingsTwoSidedCohortAtlas
import Definitions.hex_05.hex_50.Def_RectangleTilingsProtectedLeadPlacement
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_22.hex_c7.Def_RectangleTilingsCohortLayoutFamily
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_21.hex_fb.Def_RectangleTilingsPeriodicRodExterior
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Theorems.hex_fc.hex_ed.Thm_ContinuousRectangleTilings_ProtectedNetworkLayout_nativeLead_commonContacts
import Theorems.hex_34.hex_16.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveRegularMixedProjectedExterior_of_endpoint_gaps_three

/-!
# Exterior detours for finite protected networks

A connected collar containing all exposed neighbours of a removed
piece preserves connectivity. For a straight corridor this collar is
the actual eight-box annulus. Its only uncovered exit sites lie
in the two literal end windows.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings





















namespace StraightCorridorShell

variable {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}









theorem neighbour_mem_collar_or_end (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    {x y : Site 3} (hx : x ∉ core.cells) (hy : y ∈ core.cells) (hxy : WireGridAdjacent x y) :
    x ∈ outer.cells \ core.cells ∨ x ∈ endSites outer core axis := by
  obtain ⟨i, hi, ht⟩ := hxy
  by_cases hxo : x ∈ outer.cells
  · exact Or.inl ⟨hxo, hx⟩
  · have hyOuter : y ∈ outer.cells := by
      intro j
      obtain ⟨hlo, _, hhi⟩ := G.nested hg.le j
      exact ⟨hlo.trans (hy j).1, lt_of_lt_of_le (hy j).2 hhi⟩
    have hFail : ¬ (outer.lower i ≤ x i ∧ x i < outer.upper i) := by
      intro hI
      apply hxo
      intro j
      by_cases hj : j = i
      · simpa only [hj] using hI
      · simpa only [ht j hj] using hyOuter j
    have heq : i = axis := by
      by_contra hne
      have hlo := G.transverse i hne (some false)
      have hhi := G.transverse i hne (some true)
      simp only [annularGridInterval] at hlo hhi
      have h := hy i
      rcases hi with hi | hi <;> exact hFail ⟨by omega, by omega⟩
    subst i
    right
    refine ⟨?_, fun j hj => by simpa only [ht j hj] using hy j⟩
    have h := hyOuter axis
    rcases hi with hi | hi <;> omega





end StraightCorridorShell

end ContinuousRectangleTilings

end

/-! The exterior chart requires separation of actual endpoints. -/
set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedRodExterior



theorem EndpointGaps.weaken {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3}
    {box : ι → HalfOpenLatticeBox 3} {fat width : ℕ}
    (h : EndpointGaps I B box fat) (hWidth : width ≤ fat) :
    EndpointGaps I B box width :=
  fun j x y hx hy hxy => (Int.ofNat_le.mpr hWidth).trans (h j x y hx hy hxy)







end ContinuousRectangleTilings.ProjectedRodExterior

/-! Exact readback of a late receiver in the restored chart. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings



/-- The true endpoint cell at a live native outside corner can be read
off before any other charts have been constructed or restored. -/
theorem exists_cornerReceiverGridCell {ι ε : Type}
    (I : Finset ι) (T : Finset ε) (B R : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (core : ε → HalfOpenLatticeBox 3)
    (levels : Fin 3 → Finset ℤ) (i : Fin 3) (side : Bool)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hNodes : ∀ p ∈ I, ∀ j, (node p).lower j ∈ levels j ∧ (node p).upper j ∈ levels j)
    (hCores : ∀ e ∈ T, ∀ j, (core e).lower j ∈ levels j ∧ (core e).upper j ∈ levels j)
    (hR : ∀ j, R.lower j ∈ levels j ∧ R.upper j ∈ levels j) (hPos : ∀ j, R.lower j < R.upper j) :
    let background := B.finsetCells \ (I.biUnion (fun p => (node p).finsetCells) ∪ T.biUnion fun e => (core e).finsetCells)
    enclosureFaceNeighborSite R i side ∈ background →
    ∃ C : HalfOpenLatticeBox 3, C.IsGridCell levels ∧ C.lower ∈ background ∧
      (if side then C.upper i = R.lower i else C.lower i = R.upper i) ∧
      ∀ j ≠ i, R.lower j = C.lower j ∧ C.upper j ≤ R.upper j := by
  intro background hCorner
  let x := enclosureFaceNeighborSite R i side
  have hx : x ∈ B.cells := (B.mem_finsetCells_iff _).mp (Finset.mem_sdiff.mp hCorner).1
  obtain ⟨C, hGrid, hxC⟩ := HalfOpenLatticeBox.exists_gridCell_containing levels x
    (fun j => ⟨B.lower j, (hB j).1, (hx j).1⟩) (fun j => ⟨B.upper j, (hB j).2, (hx j).2⟩)
  have hCL : C.lower ∈ C.cells := fun j => ⟨le_rfl, (hGrid j).2.2.1⟩
  have hCorner' : C.lower ∈ background := by
    have hIn := (hGrid.mem_box_iff hB hxC hCL).mp hx
    refine Finset.mem_sdiff.mpr ⟨(B.mem_finsetCells_iff _).mpr hIn, ?_⟩
    intro ho
    apply (Finset.mem_sdiff.mp hCorner).2
    rcases Finset.mem_union.mp ho with h | h
    · obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp,
        ((node p).mem_finsetCells_iff _).mpr ((hGrid.mem_box_iff (hNodes p hp) hxC hCL).mpr
          (((node p).mem_finsetCells_iff _).mp h))⟩)
    · obtain ⟨e, he, h⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he,
        ((core e).mem_finsetCells_iff _).mpr ((hGrid.mem_box_iff (hCores e he) hxC hCL).mpr
          (((core e).mem_finsetCells_iff _).mp h))⟩)
  have hTang (j : Fin 3) (hj : j ≠ i) : R.lower j = C.lower j ∧ C.upper j ≤ R.upper j := by
    have he := hxC j
    simp only [x, enclosureFaceNeighborSite, Function.update_of_ne hj] at he
    have hl := hGrid.level_outside (hR j).1
    have hu := hGrid.level_outside (hR j).2
    have h := hPos j
    omega
  refine ⟨C, hGrid, hCorner', ?_, hTang⟩
  · have h := hxC i
    cases side
    · have hh := hGrid.level_outside (hR i).2
      simp only [x, enclosureFaceNeighborSite, Function.update_self, Bool.false_eq_true, if_false] at h ⊢
      omega
    · have hh := hGrid.level_outside (hR i).1
      simp only [x, enclosureFaceNeighborSite, Function.update_self, if_true] at h ⊢
      omega



end ContinuousRectangleTilings

end

/-! At a true physical corner, only a registered tube mouth can block the outside site. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings



theorem enclosureFaceInnerCornerSite_mem (R : HalfOpenLatticeBox 3) (axis : Fin 3) (side : Bool)
    (hR : ∀ j, R.lower j < R.upper j) : enclosureFaceInnerCornerSite R axis side ∈ R.cells := by
  intro j
  by_cases hj : j = axis
  · subst j
    have h := hR axis
    cases side <;> simp [enclosureFaceInnerCornerSite] <;> omega
  · simpa only [enclosureFaceInnerCornerSite, Function.update_of_ne hj] using And.intro (le_refl (R.lower j)) (hR j)

theorem enclosureFaceInnerCornerSite_adjacent (R : HalfOpenLatticeBox 3) (axis : Fin 3) (side : Bool) :
    WireGridAdjacent (enclosureFaceInnerCornerSite R axis side) (enclosureFaceNeighborSite R axis side) := by
  refine ⟨axis, ?_, fun j hj => ?_⟩
  · cases side <;> simp [enclosureFaceInnerCornerSite, enclosureFaceNeighborSite]
  · simp only [enclosureFaceInnerCornerSite, enclosureFaceNeighborSite, Function.update_of_ne hj]

/-- A straight tube that stays outside a room cannot occupy its
outside corner point unless it has an end site at the inside corner.
The exterior collars handle all other tube axes and tangential approaches. -/
theorem StraightCorridorShell.cornerNeighbor_avoids_core {R outer core : HalfOpenLatticeBox 3}
    {axis : Fin 3} {g : ℤ} (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    (normal : Fin 3) (side : Bool) (hR : ∀ j, R.lower j < R.upper j)
    (hOut : Disjoint outer.cells R.cells)
    (hEnd : enclosureFaceInnerCornerSite R normal side ∉ StraightCorridorShell.endSites outer core axis) :
    enclosureFaceNeighborSite R normal side ∉ core.cells := by
  intro hCore
  have hInside := enclosureFaceInnerCornerSite_mem R normal side hR
  have hNon : enclosureFaceInnerCornerSite R normal side ∉ core.cells := by
    intro h
    have hNest := G.nested hg.le
    exact Set.disjoint_left.mp hOut (fun j => ⟨(hNest j).1.trans (h j).1,
      (h j).2.trans_le (hNest j).2.2⟩) hInside
  rcases G.neighbour_mem_collar_or_end hg hNon hCore (enclosureFaceInnerCornerSite_adjacent R normal side) with h | h
  · exact Set.disjoint_left.mp hOut h.1 hInside
  · exact hEnd h



end ContinuousRectangleTilings

end

/-! Discover the literal coarse receiving cell from physical corridor data. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings



/-- A free registered corner stays available in the actual network
grid. The adjacent cell has the normal depth and actual tangent
overlap needed by the positive projected outlet. -/
theorem exists_nativeExteriorCornerReceiver {ι ε : Type}
    (I : Finset ι) (T : Finset ε) (B free : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer core : ε → HalfOpenLatticeBox 3)
    (tubeAxis : ε → Fin 3) (tubeWidth : ε → ℤ)
    (r : ι) (hr : r ∈ I) (axis : Fin 3) (side : Bool)
    (levels : Fin 3 → Finset ℤ) (fat required : ℤ) (depth : ℕ)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hNodes : ∀ p ∈ I, ∀ j, (node p).lower j ∈ levels j ∧ (node p).upper j ∈ levels j)
    (hCores : ∀ e ∈ T, ∀ j, (core e).lower j ∈ levels j ∧ (core e).upper j ∈ levels j)
    (hGap : ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → fat ≤ y - x)
    (hNest : (node r).IsNestedIn B) (hPos : ∀ j, (node r).lower j < (node r).upper j)
    (hFace : if side then B.lower axis < (node r).lower axis else (node r).upper axis < B.upper axis)
    (hApart : ∀ p ∈ I, p ≠ r → (node r).SeparatedBy (node p) 1)
    (hShell : ∀ e ∈ T, StraightCorridorShell (outer e) (core e) (tubeAxis e) (tubeWidth e))
    (hWidth : ∀ e ∈ T, 0 < tubeWidth e)
    (hOuter : ∀ e ∈ T, Disjoint (outer e).cells (node r).cells)
    (hMouth : ∀ e ∈ T, enclosureFaceInnerCornerSite (node r) axis side ∉
      StraightCorridorShell.endSites (outer e) (core e) (tubeAxis e))
    (hDepth : (depth : ℤ) ≤ fat) (hRequired : required < fat)
    (hFree : ∀ j ≠ axis, free.lower j = (node r).lower j ∧ required < free.upper j - free.lower j) :
    let R := node r
    let background := B.finsetCells \ (I.biUnion (fun p => (node p).finsetCells) ∪ T.biUnion fun e => (core e).finsetCells)
    ∃ receiver : HalfOpenLatticeBox 3, receiver.IsGridCell levels ∧ receiver.lower ∈ background ∧
      (if side then receiver.upper axis = R.lower axis else receiver.lower axis = R.upper axis) ∧
      (receiver.lower axis ≤ (R.farLayerBox axis side depth).lower axis ∧
        (R.farLayerBox axis side depth).upper axis ≤ receiver.upper axis) ∧
      (∀ j ≠ axis, R.lower j = receiver.lower j ∧ receiver.upper j ≤ R.upper j) ∧
      ∀ j ≠ axis, required < min (free.upper j) (receiver.upper j) - max (free.lower j) (receiver.lower j) := by
  intro R background
  have hRaw := enclosureFaceNeighborSite_mem_exterior B I node r hr R rfl axis side hNest hPos hFace hApart
  have hCorner : enclosureFaceNeighborSite R axis side ∈ background := by
    obtain ⟨hA, hOmit⟩ := Finset.mem_sdiff.mp hRaw
    refine Finset.mem_sdiff.mpr ⟨hA, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with ho | ht
    · exact hOmit ho
    · obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp ht
      exact (hShell e he).cornerNeighbor_avoids_core (hWidth e he) axis side hPos (hOuter e he) (hMouth e he)
        (((core e).mem_finsetCells_iff _).mp hx)
  obtain ⟨receiver, hGrid, hIn, hFace, hTang⟩ := exists_cornerReceiverGridCell I T B R node core levels axis side
    hB hNodes hCores (hNodes r hr) hPos hCorner
  have hWide (j : Fin 3) : fat ≤ receiver.upper j - receiver.lower j :=
    hGap j _ _ (hGrid j).1 (hGrid j).2.1 (hGrid j).2.2.1
  refine ⟨receiver, hGrid, hIn, hFace, ?_, hTang, ?_⟩
  · have hw := hWide axis
    cases side <;> simp [HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab] at hFace ⊢ <;> omega
  · intro j hj
    obtain ⟨hl, hu⟩ := hFree j hj
    have he := (hTang j hj).1
    change (node r).lower j = receiver.lower j at he
    rw [hl, ← he, max_self]
    apply lt_sub_iff_add_lt.mpr
    apply lt_min <;> have h := hWide j <;> omega

end ContinuousRectangleTilings

end

/-! Common receiving cells for native movers and raw stationary collars. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings



namespace ProjectedReceiverSite

variable {Q : Finset (Box 3)} {M a K K' gap height : ℕ}
  {R : HalfOpenLatticeBox 3} {omitted : Finset (Site 3)}



end ProjectedReceiverSite

/-- Choose real receiver cells simultaneously for arbitrary local outlet
axes. A raw stationary rod may use a completely different free face from
the neighbouring native F/G branch. There is no shared-corner assumption. -/
theorem exists_projectedReceiverPackets_from_sites
    {Q : Finset (Box 3)} {M a K gap height : ℕ}
    {κ ι ε : Type} [Fintype κ]
    (I : Finset ι) (T : Finset ε) (B : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer tubeCore : ε → HalfOpenLatticeBox 3)
    (tubeAxis : ε → Fin 3) (tubeWidth : ε → ℤ) (levels : Fin 3 → Finset ℤ)
    (fat : ℤ) (nativeNode : κ → ι) (omitted : κ → Finset (Site 3))
    (S : ∀ i, ProjectedReceiverSite Q M a K gap height (node (nativeNode i)) (omitted i))
    (hIndex : ∀ i, nativeNode i ∈ I)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hNodes : ∀ p ∈ I, ∀ j, (node p).lower j ∈ levels j ∧ (node p).upper j ∈ levels j)
    (hCores : ∀ e ∈ T, ∀ j, (tubeCore e).lower j ∈ levels j ∧ (tubeCore e).upper j ∈ levels j)
    (hGap : ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → fat ≤ y - x)
    (hNest : ∀ p ∈ I, (node p).IsNestedIn B) (hPos : ∀ p ∈ I, ∀ j, (node p).lower j < (node p).upper j)
    (hApart : (I : Set ι).Pairwise fun p q => (node p).SeparatedBy (node q) 1)
    (hShell : ∀ e ∈ T, StraightCorridorShell (outer e) (tubeCore e) (tubeAxis e) (tubeWidth e))
    (hWidth : ∀ e ∈ T, 0 < tubeWidth e)
    (hOuter : ∀ e ∈ T, ∀ p ∈ I, Disjoint (outer e).cells (node p).cells)
    (hDepth : (height : ℤ) ≤ fat) (hRequired : ∀ i, (S i).required < fat) :
    let R (i : κ) := node (nativeNode i)
    let background := B.finsetCells \ (I.biUnion (fun p => (node p).finsetCells) ∪
      T.biUnion fun e => (tubeCore e).finsetCells)
    (∀ i, if (S i).side then B.lower (S i).axis < (R i).lower (S i).axis
      else (R i).upper (S i).axis < B.upper (S i).axis) →
    (∀ i e, e ∈ T → enclosureFaceInnerCornerSite (R i) (S i).axis (S i).side ∉
      StraightCorridorShell.endSites (outer e) (tubeCore e) (tubeAxis e)) →
    ∃ (receiver : κ → HalfOpenLatticeBox 3) (X : ∀ i, ExteriorReceiver Q M a K gap (R i)),
      (∀ i, (receiver i).IsGridCell levels ∧ (receiver i).lower ∈ background) ∧
      (∀ i, FiniteRegionTiling Q (((R i).finsetCells \ omitted i) ∪ (X i).output)) ∧
      (∀ i, (receiver i).lower (X i).axis ≤ (X i).receivingBox.lower (X i).axis ∧
        (X i).receivingBox.upper (X i).axis ≤ (receiver i).upper (X i).axis) ∧
      (∀ i j, j ≠ (X i).axis → (receiver i).lower j ≤ (X i).frame.frame.box.lower j ∧
        (X i).frame.frame.box.upper j ≤ (receiver i).upper j) ∧
      (∀ i j, j ≠ (X i).axis → (R i).lower j ≤ (receiver i).lower j ∧ (receiver i).upper j ≤ (R i).upper j) ∧
      ∀ i, if (X i).reflected then (receiver i).upper (X i).axis = (R i).lower (X i).axis
        else (receiver i).lower (X i).axis = (R i).upper (X i).axis := by
  classical
  intro R background hFar hMouth
  choose receiver hGrid hLive hShared hNormal hCover hOverlap using fun i =>
    exists_nativeExteriorCornerReceiver I T B (S i).corner node outer tubeCore tubeAxis tubeWidth
      (nativeNode i) (hIndex i) (S i).axis (S i).side levels fat (S i).required height hB hNodes hCores hGap
      (hNest _ (hIndex i)) (hPos _ (hIndex i)) (hFar i) (fun p hp hn => hApart (hIndex i) hp hn.symm)
      hShell hWidth (fun e he => hOuter e he _ (hIndex i)) (hMouth i) hDepth (hRequired i) (S i).corner_width
  choose X hAxis hSide hHeight hFrame hPositive using fun i => (S i).fill (receiver i) (hOverlap i)
  refine ⟨receiver, X, fun i => ⟨hGrid i, hLive i⟩, hPositive, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [ExteriorReceiver.receivingBox, hAxis i, hSide i, hHeight i] using hNormal i
  · intro i j hj
    exact hFrame i j (by simpa only [hAxis i] using hj)
  · intro i j hj
    have h := hCover i j (by simpa only [hAxis i] using hj)
    exact ⟨h.1.le, h.2⟩
  · intro i
    simpa only [hAxis i, hSide i] using hShared i

end ContinuousRectangleTilings

end

/-! Exact indexing of all late cohort rooms and tubes in the common exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- List each occupied core and arm once, followed by each literal
internal corridor core. This is exactly the occupied room convention
used by the coarse exterior. -/
theorem ProtectedNetworkLayout.innerNetwork_eq_rooms_union_links
    {V E : Type} [Fintype V] [Fintype E] {g : ℤ} (L : ProtectedNetworkLayout V E g) :
    L.innerNetwork =
      (Finset.univ.biUnion fun v => roomInnerNetwork (L.room v) (L.roomCore v) (L.arms v)) ∪
        Finset.univ.biUnion (fun e => (L.corridorCore e).finsetCells) := by
  classical
  ext x
  simp only [ProtectedNetworkLayout.innerNetwork, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨v | e, h⟩
    · exact Or.inl ⟨v, h⟩
    · exact Or.inr ⟨e, h⟩
  · rintro (⟨v, h⟩ | ⟨e, h⟩)
    · exact ⟨Sum.inl v, h⟩
    · exact ⟨Sum.inr e, h⟩



end ContinuousRectangleTilings

end

/-! Positive projected exteriors for any separated finite set of literal cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior





/-- The exact projected shell is filled using local outlets and the actual
common coarse atlas. The receiver cells and packets are chosen in the proof. -/
theorem TwoAxisCondition.exists_positiveRegularProjectedExterior_from_sites_of_endpoint_gaps_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N nativeBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap height chartFat : ℕ, clearance ≤ gap → fat ≤ chartFat →
      ∀ {κ σ V ε : Type} [Fintype κ] [Fintype σ] [Fintype V]
        (tubes : Finset ε) (B : HalfOpenLatticeBox 3) (R : κ → HalfOpenLatticeBox 3)
        (stationary : σ → HalfOpenLatticeBox 3) (room inner : V → HalfOpenLatticeBox 3)
        (arms : V → Finset AnnularRoomIndex) (outer tubeCore : ε → HalfOpenLatticeBox 3)
        (axis : ε → Fin 3) (g : ε → ℤ)
        (core : κ → Finset (Site 3))
        (S : ∀ p, ProjectedReceiverSite Q M a K gap height (R p) (core p)),
      let raw : κ ⊕ σ → HalfOpenLatticeBox 3 := Sum.elim R stationary
      let node : (κ ⊕ σ) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim raw room
      let I := (Finset.univ : Finset ((κ ⊕ σ) ⊕ V))
      let all := (I.disjSum tubes).disjSum (Finset.univ : Finset V)
      let atlasBox : (((κ ⊕ σ) ⊕ V) ⊕ ε) ⊕ V → HalfOpenLatticeBox 3 :=
        Sum.elim (Sum.elim node tubeCore) inner
      let n := 2 * all.card + 2
      let background := B.finsetCells \ (I.biUnion (fun i => (node i).finsetCells) ∪
        tubes.biUnion fun e => (tubeCore e).finsetCells)
      let occupied (v : V) := (inner v).finsetCells ∪
        (arms v).biUnion fun t => (annularGridCell (room v) (inner v) t).finsetCells
      let reserved := ((Finset.univ.biUnion fun p => (stationary p).finsetCells) ∪
        tubes.biUnion fun e => (tubeCore e).finsetCells) ∪ Finset.univ.biUnion occupied
      EndpointGaps all B atlasBox chartFat →
      (∀ i, (node i).IsNestedIn B) → (∀ i j, (node i).lower j < (node i).upper j) →
      (∀ i, ProjectedRodExterior.NonspanningTwo B (node i)) →
      (Pairwise fun i k => (node i).SeparatedBy (node k) 1) →
      (∀ e ∈ tubes, StraightCorridorShell (outer e) (tubeCore e) (axis e) (g e)) →
      (∀ e ∈ tubes, 0 < g e) →
      (∀ e ∈ tubes, (outer e).IsNestedIn B) →
      (∀ e ∈ tubes, ∀ i, Disjoint (outer e).cells (node i).cells) →
      (∀ e ∈ tubes, TubeEndAttachment I B node (outer e) (tubeCore e) (axis e)) →
      (∀ e ∈ tubes, ∀ f ∈ tubes, e ≠ f → Disjoint (outer e).cells (tubeCore f).cells) →
      (∀ v, AnnularRoomMargins (room v) (inner v) (chartFat : ℤ)) →
      (∀ v, arms v ⊆ annularRoomArms) →
      (∀ v e, e ∈ tubes → ∀ x ∈ (room v).cells,
        x ∈ StraightCorridorShell.endSites (outer e) (tubeCore e) (axis e) →
        ∀ j ≠ axis e, (inner v).lower j ≤ x j ∧ x j < (inner v).upper j) →
      background.Nonempty → (n * n) ^ 3 + 26 * Fintype.card V ≤ N → Fintype.card κ ≤ nativeBound →
      (∀ p, (R p).finsetCells ⊆ B.finsetCells \ reserved) →
      (∀ p, core p ⊆ (R p).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((a * M + gap : ℕ) : ℤ))) →
      (height : ℤ) ≤ chartFat → (∀ p, (S p).required < chartFat) →
      (∀ p, if (S p).side then B.lower (S p).axis < (R p).lower (S p).axis
        else (R p).upper (S p).axis < B.upper (S p).axis) →
      (∀ p e, e ∈ tubes → enclosureFaceInnerCornerSite (R p) (S p).axis (S p).side ∉
        StraightCorridorShell.endSites (outer e) (tubeCore e) (axis e)) →
      finiteRegionCharge Q (B.finsetCells \ (reserved ∪ Finset.univ.biUnion core)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (reserved ∪ Finset.univ.biUnion core)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hQ.exists_positiveRegularMixedProjectedExterior_of_endpoint_gaps_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N nativeBound ha => ?_⟩
  obtain ⟨fat, clear, hFat, hClear, fill⟩ := fill a K N nativeBound ha
  refine ⟨fat, clear, hFat, hClear, ?_⟩
  intro gap height chartFat hGap hFatLe κ σ V ε _ _ _ tubes B R stationary room inner arms outer tubeCore axis g core S
    raw node I all atlasBox n background occupied reserved hGapLevels hNodes hPos hNonspan hApart
    hShell hPosG hOut hAvoid hEnds hTube hRoom hArms hCenter hBackground hN hCount hRaw hCore hRGap
    hDepth hRequired hFar hMouth hZero
  let levels := ProjectedRodExterior.endpointLevels all B atlasBox
  have hLevelSub (t : (((κ ⊕ σ) ⊕ V) ⊕ ε) ⊕ V) (ht : t ∈ all) (j : Fin 3) :
      (atlasBox t).lower j ∈ levels j ∧ (atlasBox t).upper j ∈ levels j := by
    simp only [levels, ProjectedRodExterior.endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩))⟩
  have hBoxLevels (t : (κ ⊕ σ) ⊕ V) (_ht : t ∈ I) (j : Fin 3) :
      (node t).lower j ∈ levels j ∧ (node t).upper j ∈ levels j :=
    hLevelSub (.inl (.inl t)) (by simp [all, I]) j
  have hTubeLevels (t : ε) (ht : t ∈ tubes) (j : Fin 3) :
      (tubeCore t).lower j ∈ levels j ∧ (tubeCore t).upper j ∈ levels j :=
    hLevelSub (.inl (.inr t)) (by simp [all, ht]) j
  obtain ⟨receiver, X, hMark, hLocal, hNormal, hTang, hCover, hFace⟩ :=
    exists_projectedReceiverPackets_from_sites I tubes B node outer tubeCore axis g levels chartFat
      (fun p => Sum.inl (Sum.inl p)) core S (by simp [I])
      (by simp [levels, ProjectedRodExterior.endpointLevels])
      hBoxLevels hTubeLevels hGapLevels (fun t _ => hNodes t) (fun t _ => hPos t)
      (fun _ _ _ _ h => hApart h) hShell hPosG (fun e he p _ => hAvoid e he p)
      hDepth hRequired hFar hMouth

  have hLess : (fat : ℤ) ≤ (chartFat : ℤ) := Int.ofNat_le.mpr hFatLe
  exact fill gap hGap tubes B R stationary room inner arms outer tubeCore axis g core X receiver
    (hGapLevels.weaken hFatLe) hNodes hPos hNonspan hApart
    hShell hPosG hOut hAvoid hEnds hTube (fun v j c => hLess.trans (hRoom v j c)) hArms hCenter
    hBackground hN hCount (fun p => Or.inl (hMark p)) hRaw hCore hRGap hLocal hNormal hTang hCover hFace hZero

end ContinuousRectangleTilings

end

/-! The complete projected event complement uses the actual common endpoint atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 17000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



/-- Fill the precise projected complement of actual native nodes,
stationary reserves and the entire regular layout. The proof discovers
the atlas, its corner receiver cells and their positive packet tilings.
The core-width and quantifier order allow a late common mesh. -/
theorem TwoAxisCondition.exists_positiveActualNativeProjectedExterior_of_endpoint_gaps_three_p2mProof_e9b1ea6ef7f0
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ B ∈ Q, ∀ j, (B j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N nativeBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap height chartFat : ℕ, clearance ≤ gap → fat ≤ chartFat →
      ∀ {V E J κ σ : Type} [Fintype V] [Fintype E] [Fintype J] [Fintype κ] [Fintype σ]
        (B : HalfOpenLatticeBox 3) (R : κ → HalfOpenLatticeBox 3) (stationary : σ → HalfOpenLatticeBox 3)
        (mesh : ℕ) (_hMesh : 0 < mesh) (L : ProtectedNetworkLayout V E (mesh : ℤ))
        (owner : J → κ) (q : J → Site 3) (side : J → Bool) (remote : J → V)
        (omitted : κ → Finset (Site 3))
        (S : ∀ p, ProjectedReceiverSite Q M a K gap height (R p) (omitted p)),
      let node : (κ ⊕ σ) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim (Sum.elim R stationary) L.room
      let outer (e : E ⊕ J) := e.elim L.corridor
        (fun t => nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false)
      let core (e : E ⊕ J) := e.elim L.corridorCore
        (fun t => nativeWideLeadTube (R (owner t)) mesh (q t) (side t) true)
      let atlasBox : ((((κ ⊕ σ) ⊕ V) ⊕ (E ⊕ J)) ⊕ V) → HalfOpenLatticeBox 3 :=
        Sum.elim (Sum.elim node core) L.roomCore
      let atlasKeys := ((Finset.univ : Finset ((κ ⊕ σ) ⊕ V)).disjSum
        (Finset.univ : Finset (E ⊕ J))).disjSum (Finset.univ : Finset V)
      let n := 2 * (Fintype.card κ + Fintype.card σ + Fintype.card V + (Fintype.card E + Fintype.card J) +
        Fintype.card V) + 2
      let late := L.innerNetwork ∪ Finset.univ.biUnion fun t =>
        (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) true).finsetCells
      let saved := (Finset.univ.biUnion fun p => (stationary p).finsetCells) ∪ late
      let background := B.finsetCells \ (Finset.univ.biUnion (fun i => (node i).finsetCells) ∪
        Finset.univ.biUnion (fun e => (core e).finsetCells))
      chartFat ≤ mesh → ProjectedRodExterior.EndpointGaps atlasKeys B atlasBox chartFat →
      (∀ p, (node p).IsNestedIn B) → (∀ p j, (node p).lower j < (node p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (node p)) →
      (Pairwise fun p r => (node p).SeparatedBy (node r) 1) →
      (∀ t, (S (owner t)).axis = 2 ∧ (S (owner t)).side = side t) →
      (∀ t, L.room (remote t) = placedGridRoom mesh (q t) ∧ L.roomCore (remote t) = placedGridCore mesh (q t)) →
      (∀ t j, j ≠ (2 : Fin 3) → (R (owner t)).lower j ≤ (placedGridRoom mesh (q t)).lower j ∧
        (placedGridRoom mesh (q t)).upper j ≤ (R (owner t)).upper j) →
      (∀ t, (mesh : ℤ) ≤ (nativeWideLeadEnds (R (owner t)) mesh (q t) (side t)).2 -
        (nativeWideLeadEnds (R (owner t)) mesh (q t) (side t)).1) →
      (∀ e, (outer e).IsNestedIn B) →
      (∀ e p, Disjoint (outer e).cells (node p).cells) →
      (Pairwise fun e d => Disjoint (outer e).finsetCells (outer d).finsetCells) →
      (Nonempty κ ∨ background.Nonempty) →
      (n * n) ^ 3 + 26 * Fintype.card V ≤ N → Fintype.card κ ≤ nativeBound →
      (∀ p, (R p).finsetCells ⊆ B.finsetCells \ saved) →
      (∀ p, omitted p ⊆ (R p).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((a * M + gap : ℕ) : ℤ))) →
      (height : ℤ) ≤ chartFat → (∀ p, (S p).required < chartFat) →
      (∀ p, if (S p).side then B.lower (S p).axis < (R p).lower (S p).axis
        else (R p).upper (S p).axis < B.upper (S p).axis) →
      finiteRegionCharge Q (B.finsetCells \ (saved ∪ Finset.univ.biUnion omitted)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (saved ∪ Finset.univ.biUnion omitted)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hQ.exists_positiveRegularProjectedExterior_from_sites_of_endpoint_gaps_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun a K N nativeBound ha => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := fill a K N nativeBound ha
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro gap height chartFat hGap hFloor V E J κ σ _ _ _ _ _ B R stationary mesh hMesh L owner q side remote omitted S
    node outer core atlasBox atlasKeys n late saved background hMeshFat hCut hNest hPos hNonspan hApart hOwn hRoom hFit
    hLength hOuter hOuterAway hTubeApart hLive hN hCount hR hOmit hRG hDepth hRequired hFar hZero
  let axis (e : E ⊕ J) : Fin 3 := e.elim L.axis (fun _ => 2)
  have hMg := Int.natCast_pos.mpr hMesh
  have hShell (e : E ⊕ J) : StraightCorridorShell (outer e) (core e) (axis e) (mesh : ℤ) := by
    cases e with
    | inl e => exact L.corridorShell e
    | inr t => exact nativeWideLead_shell (R (owner t)) mesh (q t) (side t) (hLength t)
  obtain ⟨hEnd, hCenter, hMouth⟩ :=
    L.nativeLead_commonContacts B R stationary mesh hMesh owner q side remote
      (fun p => (S p).axis) (fun p => (S p).side) hOwn hRoom (fun p => hPos (.inl (.inl p))) hFit hApart
  have hBackground : background.Nonempty := by
    rcases hLive with hn | hp
    · obtain ⟨p⟩ := hn
      let x := enclosureFaceNeighborSite (R p) (S p).axis (S p).side
      have hx : x ∈ cohortCommonExterior B Finset.univ node :=
        enclosureFaceNeighborSite_mem_exterior B Finset.univ node (.inl (.inl p))
          (Finset.mem_univ _) (R p) rfl (S p).axis (S p).side (hNest (.inl (.inl p))) (hPos (.inl (.inl p))) (hFar p)
          (fun t _ h => hApart h.symm)
      obtain ⟨hXB, hAway⟩ := Finset.mem_sdiff.mp hx
      refine ⟨x, Finset.mem_sdiff.mpr ⟨hXB, ?_⟩⟩
      intro h
      rcases Finset.mem_union.mp h with hn | he
      · exact hAway hn
      · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp he
        exact (hShell e).cornerNeighbor_avoids_core hMg (S p).axis (S p).side
          (hPos (.inl (.inl p))) (hOuterAway e (.inl (.inl p))) (hMouth p e)
          (((core e).mem_finsetCells_iff _).mp he)
    · exact hp
  let occupied (v : V) := (L.roomCore v).finsetCells ∪
    (L.arms v).biUnion fun t => (annularGridCell (L.room v) (L.roomCore v) t).finsetCells
  have hTube :
      (Finset.univ.biUnion fun e : E ⊕ J => (core e).finsetCells) =
        (Finset.univ.biUnion fun e : E => (L.corridorCore e).finsetCells) ∪
          Finset.univ.biUnion (fun t : J => (nativeWideLeadTube (R (owner t)) mesh (q t) (side t) true).finsetCells) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨e | t, h⟩
      · exact Or.inl ⟨e, h⟩
      · exact Or.inr ⟨t, h⟩
    · rintro (⟨e, h⟩ | ⟨t, h⟩)
      · exact ⟨.inl e, h⟩
      · exact ⟨.inr t, h⟩
  have hSaved :
      (((Finset.univ.biUnion fun p => (stationary p).finsetCells) ∪
        Finset.univ.biUnion (fun e : E ⊕ J => (core e).finsetCells)) ∪
        Finset.univ.biUnion occupied) = saved := by
    rw [hTube]
    unfold saved late
    rw [L.innerNetwork_eq_rooms_union_links]
    change _ = _ ∪ ((Finset.univ.biUnion occupied ∪ _) ∪ _)
    ac_rfl
  rw [← hSaved] at hR hZero ⊢
  apply fill gap height chartFat hGap hFloor Finset.univ B R stationary L.room L.roomCore L.arms
    outer core axis (fun _ => (mesh : ℤ)) omitted S
  · exact hCut
  · exact hNest
  · exact hPos
  · exact hNonspan
  · exact hApart
  · exact fun e _ => hShell e
  · exact fun _ _ => hMg
  · exact fun e _ => hOuter e
  · exact fun e _ p => hOuterAway e p
  · exact fun e _ => hEnd e
  · intro e _ d _ hne
    have hD := hTubeApart hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply Finset.disjoint_left.mp hD (((outer e).mem_finsetCells_iff _).mpr hx)
    exact ((outer d).mem_finsetCells_iff _).mpr fun j =>
      ⟨((hShell d).nested hMg.le j).1.trans (hy j).1, (hy j).2.trans_le ((hShell d).nested hMg.le j).2.2⟩
  · exact fun v j c => (Int.ofNat_le.mpr hMeshFat).trans (L.roomMargins v j c)
  · exact L.arms_valid
  · exact fun v e _ x hx he j hj => hCenter v e x hx he j hj
  · exact hBackground
  · simpa only [Finset.card_disjSum, Finset.card_univ, Fintype.card_sum, n] using hN
  · exact hCount
  · exact hR
  · exact hOmit
  · exact hRG
  · exact hDepth
  · exact hRequired
  · exact hFar
  · exact fun p e _ => hMouth p e
  · exact hZero



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveActualNativeProjectedExterior_of_endpoint_gaps_three_p2mProof_e9b1ea6ef7f0 := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveActualNativeProjectedExterior_of_endpoint_gaps_three_p2mProof_e9b1ea6ef7f0
