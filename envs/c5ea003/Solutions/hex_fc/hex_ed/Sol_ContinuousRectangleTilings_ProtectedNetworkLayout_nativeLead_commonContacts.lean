-- Prove2me | solution 1 for ContinuousRectangleTilings.ProtectedNetworkLayout.nativeLead_commonContacts
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:17:30.162486+00:00
-- url     : https://prove2.me/submissions/0aa32262-8ffb-4d58-9051-4bac09310603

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
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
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
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground

/-! A real coarse tube keeps the native and regular nodes separated. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton







theorem nativeWideLead_roomProfile (R : HalfOpenLatticeBox 3) (T : ℕ) (coarse : Site 3) (reflected : Bool) :
    CorridorRoomProfile (nativeWideLeadTube R T coarse reflected false) (nativeWideLeadTube R T coarse reflected true)
      (placedGridRoom T coarse) (placedGridCore T coarse) 2 reflected := by
  constructor
  · cases reflected <;> simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab]
  · intro j hj
    simp [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]



theorem nativeWideLead_attached {ι : Type} (I : Finset ι) (base : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (native late : ι) (hNative : native ∈ I) (hLate : late ∈ I)
    (T : ℕ) (coarse : Site 3) (reflected : Bool)
    (hRoom : node late = placedGridRoom T coarse)
    (hNativePos : (node native).lower 2 < (node native).upper 2) (hT : 0 < T)
    (hTangent : ∀ j ≠ (2 : Fin 3),
      (node native).lower j ≤ (placedGridCore T coarse).lower j ∧
        (placedGridCore T coarse).upper j ≤ (node native).upper j) :
    TubeEndAttachment I base node
      (nativeWideLeadTube (node native) T coarse reflected false)
      (nativeWideLeadTube (node native) T coarse reflected true) 2 := by
  have hRoomPos : (node late).lower 2 < (node late).upper 2 := by
    rw [hRoom]
    simp [placedGridRoom]
    have h := Int.natCast_pos.mpr hT
    omega
  have hCoreRoom (j : Fin 3) :
      (node late).lower j ≤ (placedGridCore T coarse).lower j ∧
        (placedGridCore T coarse).upper j ≤ (node late).upper j := by
    rw [hRoom]
    simp [placedGridRoom, placedGridCore]
    have h := Int.natCast_nonneg T
    omega
  cases reflected
  · refine ⟨Or.inr ⟨native, hNative, ?_, hNativePos, ?_⟩, Or.inr ⟨late, hLate, ?_, hRoomPos, ?_⟩⟩
    · simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab]
    · intro j hj
      simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hTangent j hj
    · simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab, hRoom]
    · intro j hj
      simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hCoreRoom j
  · refine ⟨Or.inr ⟨late, hLate, ?_, hRoomPos, ?_⟩, Or.inr ⟨native, hNative, ?_, hNativePos, ?_⟩⟩
    · simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab, hRoom]
    · intro j hj
      simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hCoreRoom j
    · simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab]
    · intro j hj
      simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hTangent j hj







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







end ContinuousRectangleTilings

end

/-! Discover the literal coarse receiving cell from physical corridor data. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

/-- An owned wide lead leaves the near corner unused when its actual
center core has a positive transverse margin. -/
theorem nativeWideLead_innerCorner_not_end (R : HalfOpenLatticeBox 3) (T : ℕ)
    (q : Site 3) (side : Bool) (hMargin : R.lower 0 < (RectilinearNetworkSkeleton.placedGridCore T q).lower 0) :
    enclosureFaceInnerCornerSite R 2 side ∉ StraightCorridorShell.endSites
      (nativeWideLeadTube R T q side false) (nativeWideLeadTube R T q side true) 2 := by
  intro h
  have hb := h.2 0 (by decide)
  simp only [enclosureFaceInnerCornerSite, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab,
    if_true, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide)] at hb
  omega



end ContinuousRectangleTilings

end

/-! Exact attachment of physical late tubes in the common projected grid. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

/-- Actual room contacts give the two registered chart endpoints of a
straight tube. Only the physical core windows are registered. -/
theorem tubeEndAttachment_of_profiles {ι : Type}
    (I : Finset ι) (B : HalfOpenLatticeBox 3) (node : ι → HalfOpenLatticeBox 3)
    (l r : ι) (hl : l ∈ I) (hr : r ∈ I)
    (coreL coreR outer core : HalfOpenLatticeBox 3) (axis : Fin 3)
    (hL : CorridorRoomProfile outer core (node l) coreL axis true)
    (hR : CorridorRoomProfile outer core (node r) coreR axis false)
    (hLP : (node l).lower axis < (node l).upper axis)
    (hRP : (node r).lower axis < (node r).upper axis)
    (hLC : coreL.IsNestedIn (node l)) (hRC : coreR.IsNestedIn (node r)) :
    TubeEndAttachment I B node outer core axis := by
  refine ⟨Or.inr ⟨l, hl, hL.end_face, hLP, ?_⟩, Or.inr ⟨r, hr, hR.end_face.symm, hRP, ?_⟩⟩
  · intro j hj
    obtain ⟨_, _, hc, hc'⟩ := hL.transverse j hj
    rw [← hc, ← hc']
    exact ⟨(hLC j).1, (hLC j).2.2⟩
  · intro j hj
    obtain ⟨_, _, hc, hc'⟩ := hR.transverse j hj
    rw [← hc, ← hc']
    exact ⟨(hRC j).1, (hRC j).2.2⟩

theorem ProtectedNetworkLayout.room_positive_of_margin
    {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g) (hg : 0 < g) (v : V) (j : Fin 3) :
    (L.room v).lower j < (L.room v).upper j := by
  have h := L.roomMargins v j none
  have hN := (L.roomMargins v).nested hg.le j
  simp only [annularGridInterval] at h
  omega

/-- The layout's actual corridor has both registered global endpoints,
with no chart placement assumption beyond reindexing its physical rooms. -/
theorem ProtectedNetworkLayout.linkTubeAttachment
    {V E ι : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g) (hg : 0 < g)
    (I : Finset ι) (B : HalfOpenLatticeBox 3) (node : ι → HalfOpenLatticeBox 3)
    (roomKey : V → ι) (hKey : ∀ v, roomKey v ∈ I ∧ node (roomKey v) = L.room v) (e : E) :
    TubeEndAttachment I B node (L.corridor e) (L.corridorCore e) (L.axis e) := by
  apply tubeEndAttachment_of_profiles I B node (roomKey (L.left e)) (roomKey (L.right e))
    (hKey _).1 (hKey _).1 (L.roomCore (L.left e)) (L.roomCore (L.right e))
  · rw [(hKey _).2]
    exact L.leftProfile e
  · rw [(hKey _).2]
    exact L.rightProfile e
  · rw [(hKey _).2]
    exact L.room_positive_of_margin hg _ _
  · rw [(hKey _).2]
    exact L.room_positive_of_margin hg _ _
  · rw [(hKey _).2]
    exact (L.roomMargins _).nested hg.le
  · rw [(hKey _).2]
    exact (L.roomMargins _).nested hg.le



end ContinuousRectangleTilings

end

/-! Read the actual core tangents at every retained regular room. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

/-- The end site on a registered side lies in the actual room and its
two tangential coordinates lie in the room core. -/
theorem CorridorRoomProfile.endSite_mem_room
    {outer core room roomCore : HalfOpenLatticeBox 3} {axis : Fin 3} {side : Bool}
    (A : CorridorRoomProfile outer core room roomCore axis side)
    (hPos : room.lower axis < room.upper axis) (hNest : roomCore.IsNestedIn room)
    {x : Site 3}
    (hEnd : x axis = if side then outer.lower axis - 1 else outer.upper axis)
    (hTang : ∀ j ≠ axis, core.lower j ≤ x j ∧ x j < core.upper j) :
    x ∈ room.cells ∧ ∀ j ≠ axis, roomCore.lower j ≤ x j ∧ x j < roomCore.upper j := by
  have hCore (j : Fin 3) (hj : j ≠ axis) :
      roomCore.lower j ≤ x j ∧ x j < roomCore.upper j := by
    have h := A.transverse j hj
    rw [h.2.2.1, h.2.2.2]
    exact hTang j hj
  refine ⟨?_, hCore⟩
  intro j
  by_cases hj : j = axis
  · subst j
    have h := A.end_face
    cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at h hEnd <;> omega
  · obtain ⟨hl, hu⟩ := hCore j hj
    exact ⟨(hNest j).1.trans hl, hu.trans_le (hNest j).2.2⟩

/-- In the actual protected network, a tube can meet a room with
an axial end site only through the correct core window of that room.
No endpoint-grid placement condition is needed for this readback. -/
theorem ProtectedNetworkLayout.link_endSites_in_roomCoreTangents
    {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g) (hg : 0 < g)
    (v : V) (e : E) (x : Site 3) (hx : x ∈ (L.room v).cells)
    (hEnd : x ∈ StraightCorridorShell.endSites (L.corridor e) (L.corridorCore e) (L.axis e)) :
    ∀ j ≠ L.axis e, (L.roomCore v).lower j ≤ x j ∧ x j < (L.roomCore v).upper j := by
  have owner (u : V) (hu : x ∈ (L.room u).cells) : u = v := by
    by_contra hne
    have he : (Sum.inl u : V ⊕ E) ≠ Sum.inl v := fun h => hne (Sum.inl.inj h)
    exact Finset.disjoint_left.mp (L.outer_disjoint he)
      (((L.room u).mem_finsetCells_iff _).mpr hu) (((L.room v).mem_finsetCells_iff _).mpr hx)
  rcases hEnd.1 with hl | hr
  · obtain ⟨hu, ht⟩ := (L.leftProfile e).endSite_mem_room (L.room_positive_of_margin hg _ _)
      ((L.roomMargins _).nested hg.le) hl hEnd.2
    exact owner _ hu ▸ ht
  · obtain ⟨hu, ht⟩ := (L.rightProfile e).endSite_mem_room (L.room_positive_of_margin hg _ _)
      ((L.roomMargins _).nested hg.le) hr hEnd.2
    exact owner _ hu ▸ ht

/-- An end site of a native lead is either in its actual native
enclosure, or in the actual admitted coarse room with core tangents. -/
theorem nativeWideLead_endSites_in_attached_nodes
    (R : HalfOpenLatticeBox 3) (mesh : ℕ) (q : Site 3) (side : Bool)
    (hMesh : 0 < mesh) (hPos : R.lower 2 < R.upper 2)
    (hFit : ∀ j ≠ (2 : Fin 3),
      R.lower j ≤ (RectilinearNetworkSkeleton.placedGridCore mesh q).lower j ∧
        (RectilinearNetworkSkeleton.placedGridCore mesh q).upper j ≤ R.upper j)
    {x : Site 3}
    (hx : x ∈ StraightCorridorShell.endSites
      (nativeWideLeadTube R mesh q side false) (nativeWideLeadTube R mesh q side true) 2) :
    x ∈ R.cells ∨ x ∈ (RectilinearNetworkSkeleton.placedGridRoom mesh q).cells ∧
      ∀ j ≠ (2 : Fin 3), (RectilinearNetworkSkeleton.placedGridCore mesh q).lower j ≤ x j ∧
        x j < (RectilinearNetworkSkeleton.placedGridCore mesh q).upper j := by
  open RectilinearNetworkSkeleton in
  have hM := Int.natCast_pos.mpr hMesh
  open RectilinearNetworkSkeleton in
  have hRoom : (placedGridRoom mesh q).lower 2 < (placedGridRoom mesh q).upper 2 := by
    simp [placedGridRoom]
    omega
  open RectilinearNetworkSkeleton in
  have hNest : (placedGridCore mesh q).IsNestedIn (placedGridRoom mesh q) :=
    fun j => by simp only [placedGridRoom, placedGridCore]; omega
  have hTangent (j : Fin 3) (hj : j ≠ 2) :
      R.lower j ≤ x j ∧ x j < R.upper j := by
    have h := hx.2 j hj
    have ht := hFit j hj
    simp only [nativeWideLeadTube, if_true, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] at h
    exact ⟨ht.1.trans h.1, h.2.trans_le ht.2⟩
  cases side
  · rcases hx.1 with he | he
    · left
      intro j
      by_cases hj : j = 2
      · subst j
        simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab] at he
        exact ⟨by omega, by omega⟩
      · exact hTangent j hj
    · exact Or.inr ((nativeWideLead_roomProfile R mesh q false).endSite_mem_room hRoom hNest he hx.2)
  · rcases hx.1 with he | he
    · exact Or.inr ((nativeWideLead_roomProfile R mesh q true).endSite_mem_room hRoom hNest he hx.2)
    · left
      intro j
      by_cases hj : j = 2
      · subst j
        simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab] at he
        exact ⟨by omega, by omega⟩
      · exact hTangent j hj

end ContinuousRectangleTilings

end

/-! Register actual regular and native lead tubes in the same projected exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 15000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

private theorem disjoint_cells_of_separation {A B : HalfOpenLatticeBox 3} (h : A.SeparatedBy B 1) :
    Disjoint A.cells B.cells := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp (h.disjoint_finsetCells (by norm_num))
    ((A.mem_finsetCells_iff _).mpr hx) ((B.mem_finsetCells_iff _).mpr hy)

/-- The exact center attachments and all native receiving corners
follow from the physical corridor profiles. Stationary padded nodes
may use any receiving axis; only owners of native leads use axis two. -/
theorem ProtectedNetworkLayout.nativeLead_commonContacts_p2mProof_d3723aa5f0ab
    {V E J κ σ : Type} [Fintype V] [Fintype κ] [Fintype σ]
    (B : HalfOpenLatticeBox 3) (R : κ → HalfOpenLatticeBox 3) (stationary : σ → HalfOpenLatticeBox 3)
    (mesh : ℕ) (hMesh : 0 < mesh) (L : ProtectedNetworkLayout V E (mesh : ℤ))
    (owner : J → κ) (q : J → Site 3) (side : J → Bool) (remote : J → V)
    (normal : κ → Fin 3) (reflected : κ → Bool)
    (hOwn : ∀ i, normal (owner i) = 2 ∧ reflected (owner i) = side i)
    (hRoom : ∀ i, L.room (remote i) = placedGridRoom mesh (q i) ∧
      L.roomCore (remote i) = placedGridCore mesh (q i))
    (hR : ∀ p j, (R p).lower j < (R p).upper j)
    (hFit : ∀ i j, j ≠ (2 : Fin 3) →
      (R (owner i)).lower j ≤ (placedGridRoom mesh (q i)).lower j ∧
        (placedGridRoom mesh (q i)).upper j ≤ (R (owner i)).upper j) :
    let node : (κ ⊕ σ) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim (Sum.elim R stationary) L.room
    let outer (i : E ⊕ J) := i.elim L.corridor
      (fun j => nativeWideLeadTube (R (owner j)) mesh (q j) (side j) false)
    let core (i : E ⊕ J) := i.elim L.corridorCore
      (fun j => nativeWideLeadTube (R (owner j)) mesh (q j) (side j) true)
    let axis (i : E ⊕ J) := i.elim L.axis (fun _ => 2)
    Pairwise (fun p r => (node p).SeparatedBy (node r) 1) →
    (∀ i, TubeEndAttachment Finset.univ B node (outer i) (core i) (axis i)) ∧
    (∀ v i, ∀ x ∈ (L.room v).cells,
      x ∈ StraightCorridorShell.endSites (outer i) (core i) (axis i) →
      ∀ j ≠ axis i, (L.roomCore v).lower j ≤ x j ∧ x j < (L.roomCore v).upper j) ∧
    (∀ p i, enclosureFaceInnerCornerSite (R p) (normal p) (reflected p) ∉
      StraightCorridorShell.endSites (outer i) (core i) (axis i)) := by
  classical
  intro node outer core axis hApart
  have hMg := Int.natCast_pos.mpr hMesh
  have hCore (i : J) (j : Fin 3) (hj : j ≠ 2) :
      (R (owner i)).lower j ≤ (placedGridCore mesh (q i)).lower j ∧
        (placedGridCore mesh (q i)).upper j ≤ (R (owner i)).upper j := by
    have h := hFit i j hj
    simp only [placedGridRoom] at h
    simp only [placedGridCore]
    omega
  have hNativeRoom (p : κ) (v : V) : Disjoint (R p).cells (L.room v).cells :=
    disjoint_cells_of_separation (hApart (show (Sum.inl (Sum.inl p) : (κ ⊕ σ) ⊕ V) ≠ Sum.inr v from Sum.inl_ne_inr))
  have hNodeApart (p r : κ) (hne : p ≠ r) : Disjoint (R p).cells (R r).cells :=
    disjoint_cells_of_separation
      (hApart (show (Sum.inl (Sum.inl p) : (κ ⊕ σ) ⊕ V) ≠ Sum.inl (Sum.inl r) from
        fun h => hne (Sum.inl.inj (Sum.inl.inj h))))
  have hRoomApart (v u : V) (hne : v ≠ u) : Disjoint (L.room v).cells (L.room u).cells :=
    disjoint_cells_of_separation
      (hApart (show (Sum.inr v : (κ ⊕ σ) ⊕ V) ≠ Sum.inr u from fun h => hne (Sum.inr.inj h)))
  refine ⟨?_, ?_, ?_⟩
  · rintro (e | i)
    · exact L.linkTubeAttachment hMg Finset.univ B node Sum.inr (fun v => ⟨Finset.mem_univ _, rfl⟩) e
    · exact nativeWideLead_attached Finset.univ B node (.inl (.inl (owner i))) (.inr (remote i))
        (Finset.mem_univ _) (Finset.mem_univ _) mesh (q i) (side i) (hRoom i).1 (hR (owner i) 2) hMesh (hCore i)
  · intro v e x hx he j hj
    rcases e with e | i
    · exact L.link_endSites_in_roomCoreTangents hMg v e x hx he j hj
    · rcases nativeWideLead_endSites_in_attached_nodes (R (owner i)) mesh (q i) (side i) hMesh
        (hR (owner i) 2) (hCore i) he with h | ⟨h, ht⟩
      · exact (Set.disjoint_left.mp (hNativeRoom _ v) h hx).elim
      · have hRemote : x ∈ (L.room (remote i)).cells := (hRoom i).1.symm ▸ h
        by_cases hr : v = remote i
        · subst v
          rw [(hRoom i).2]
          exact ht j hj
        · exact (Set.disjoint_left.mp (hRoomApart v (remote i) hr) hx hRemote).elim
  · intro p e hEnd
    let x := enclosureFaceInnerCornerSite (R p) (normal p) (reflected p)
    have hx : x ∈ (R p).cells := enclosureFaceInnerCornerSite_mem _ _ _ (hR p)
    rcases e with e | i
    · rcases hEnd.1 with he | he
      · have hh := (L.leftProfile e).endSite_mem_room (L.room_positive_of_margin hMg _ _)
          ((L.roomMargins _).nested hMg.le) he hEnd.2
        exact Set.disjoint_left.mp (hNativeRoom p _) hx hh.1
      · have hh := (L.rightProfile e).endSite_mem_room (L.room_positive_of_margin hMg _ _)
          ((L.roomMargins _).nested hMg.le) he hEnd.2
        exact Set.disjoint_left.mp (hNativeRoom p _) hx hh.1
    · by_cases ho : p = owner i
      · subst p
        have hNear := (hFit i 0 (by decide)).1
        simp only [placedGridRoom] at hNear
        have hSide : (R (owner i)).lower 0 < (placedGridCore mesh (q i)).lower 0 := by
          simp only [placedGridCore]
          omega
        apply nativeWideLead_innerCorner_not_end _ _ _ _ hSide
        simpa only [(hOwn i).1, (hOwn i).2] using hEnd
      · rcases nativeWideLead_endSites_in_attached_nodes (R (owner i)) mesh (q i) (side i) hMesh
          (hR (owner i) 2) (hCore i) hEnd with h | ⟨h, _⟩
        · exact Set.disjoint_left.mp (hNodeApart p (owner i) ho) hx h
        · exact Set.disjoint_left.mp (hNativeRoom p (remote i)) hx ((hRoom i).1.symm ▸ h)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ProtectedNetworkLayout.nativeLead_commonContacts_p2mProof_d3723aa5f0ab := @ContinuousRectangleTilings.ProtectedNetworkLayout.nativeLead_commonContacts_p2mProof_d3723aa5f0ab
