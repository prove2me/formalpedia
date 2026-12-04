-- Prove2me | solution 1 for ContinuousRectangleTilings.FiniteRegionTiling.fillAroundStoredArrayRooms
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:12:14.859591+00:00
-- url     : https://prove2.me/submissions/799b320f-43bb-4257-b8e1-16dcd449ba68

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Data.Fintype.Pi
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_02.hex_0f.Def_RectangleTilingsTwoSidedCohortAtlas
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
import Definitions.hex_05.hex_50.Def_RectangleTilingsProtectedLeadPlacement
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_22.hex_c7.Def_RectangleTilingsCohortLayoutFamily
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-! A whole periodic holding room can be reserved in a later atlas, then positively restored around its actual arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



/-- Restore each independently positive holding room after tiling the
common exterior. The literal old footprints alone remain reserved. -/
theorem FiniteRegionTiling.restoreStoredArrayRoomInteriors
    {Q : Finset (Box 3)} {κ : Type} (I : Finset κ)
    (V U : κ → Finset (Site 3)) (base excluded : Finset (Site 3))
    (hV : (I : Set κ).PairwiseDisjoint V)
    (hFit : ∀ p ∈ I, V p ⊆ base \ excluded)
    (hU : ∀ p ∈ I, U p ⊆ V p)
    (hInterior : ∀ p ∈ I, FiniteRegionTiling Q (V p \ U p))
    (hExterior : FiniteRegionTiling Q (base \ (excluded ∪ I.biUnion V))) :
    FiniteRegionTiling Q (base \ (excluded ∪ I.biUnion U)) := by
  classical
  let patch := I.biUnion fun p => V p \ U p
  have hPatch : FiniteRegionTiling Q patch := by
    apply FiniteRegionTiling.biUnion
    · intro p hp q hq hn
      exact (hV hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset
    · exact hInterior
  have hDisj : Disjoint (base \ (excluded ∪ I.biUnion V)) patch := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_sdiff.mp hu).1⟩))
  have hEq : (base \ (excluded ∪ I.biUnion V)) ∪ patch = base \ (excluded ∪ I.biUnion U) := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨hb, h⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨hb, ?_⟩
        rintro hh
        rcases Finset.mem_union.mp hh with hh | hh
        · exact h (Finset.mem_union_left _ hh)
        · obtain ⟨p, hp, hpU⟩ := Finset.mem_biUnion.mp hh
          exact h (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hU p hp hpU⟩))
      · obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
        have hxF := Finset.mem_sdiff.mp (hFit p hp (Finset.mem_sdiff.mp hx).1)
        refine Finset.mem_sdiff.mpr ⟨hxF.1, ?_⟩
        rintro he
        rcases Finset.mem_union.mp he with he | he
        · exact hxF.2 he
        · obtain ⟨q, hq, hqU⟩ := Finset.mem_biUnion.mp he
          by_cases e : p = q
          · subst q
            exact (Finset.mem_sdiff.mp hx).2 hqU
          · exact Finset.disjoint_left.mp (hV hp hq e) (Finset.mem_sdiff.mp hx).1 (hU q hq hqU)
    · intro hx
      obtain ⟨hb, h⟩ := Finset.mem_sdiff.mp hx
      by_cases hRoom : x ∈ I.biUnion V
      · obtain ⟨p, hp, hpV⟩ := Finset.mem_biUnion.mp hRoom
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp,
          Finset.mem_sdiff.mpr ⟨hpV, fun hu => h (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hu⟩))⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, fun hu => (Finset.mem_union.mp hu).elim
          (fun he => h (Finset.mem_union_left _ he)) hRoom⟩)
  exact hEq ▸ hExterior.union hPatch hDisj

end ContinuousRectangleTilings

end

/-! Charge and positive restoration for entire held rooms in a later event atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

/-- Remove whole protected old rooms before filling the large atlas.
The extra deleted cells already have a positive local tiling, so the
actual literal exterior charge suffices to solve the coarse exterior. -/
theorem FiniteRegionTiling.fillAroundStoredArrayRooms_p2mProof_4b3ff87ff3c7
    {Q : Finset (Box 3)} {κ : Type} (I : Finset κ)
    (V U : κ → Finset (Site 3)) (base excluded : Finset (Site 3))
    (hV : (I : Set κ).PairwiseDisjoint V)
    (hFit : ∀ p ∈ I, V p ⊆ base \ excluded)
    (hU : ∀ p ∈ I, U p ⊆ V p)
    (hInterior : ∀ p ∈ I, FiniteRegionTiling Q (V p \ U p))
    (hFill : finiteRegionCharge Q (base \ (excluded ∪ I.biUnion V)) = 0 →
      FiniteRegionTiling Q (base \ (excluded ∪ I.biUnion V))) :
    finiteRegionCharge Q (base \ (excluded ∪ I.biUnion U)) = 0 →
      FiniteRegionTiling Q (base \ (excluded ∪ I.biUnion U)) := by
  classical
  intro hZero
  let patch := I.biUnion fun p => V p \ U p
  have hTile : FiniteRegionTiling Q patch := by
    apply FiniteRegionTiling.biUnion
    · intro p hp q hq hn
      exact (hV hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset
    · exact hInterior
  have hPatch : patch ⊆ base \ (excluded ∪ I.biUnion U) := by
    intro x hx
    obtain ⟨p, hp, hw⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hVx, hUx⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hB, hEx⟩ := Finset.mem_sdiff.mp (hFit p hp hVx)
    refine Finset.mem_sdiff.mpr ⟨hB, ?_⟩
    intro hu
    rcases Finset.mem_union.mp hu with he | he
    · exact hEx he
    · obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp he
      by_cases h : p = q
      · subst q
        exact hUx hu
      · exact Finset.disjoint_left.mp (hV hp hq h) hVx (hU q hq hu)
  have hE : base \ (excluded ∪ I.biUnion V) = (base \ (excluded ∪ I.biUnion U)) \ patch := by
    ext x
    constructor
    · intro hx
      obtain ⟨hb, he⟩ := Finset.mem_sdiff.mp hx
      have ha : x ∈ base \ (excluded ∪ I.biUnion U) := by
        refine Finset.mem_sdiff.mpr ⟨hb, ?_⟩
        intro hu
        apply he
        rcases Finset.mem_union.mp hu with h | h
        · exact Finset.mem_union_left _ h
        · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp h
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hU p hp hu⟩)
      refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
      intro hw
      obtain ⟨p, hp, hpw⟩ := Finset.mem_biUnion.mp hw
      exact he (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_sdiff.mp hpw).1⟩))
    · intro hx
      obtain ⟨ha, hp⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hb, hu⟩ := Finset.mem_sdiff.mp ha
      refine Finset.mem_sdiff.mpr ⟨hb, ?_⟩
      intro hv
      rcases Finset.mem_union.mp hv with he | he
      · exact hu (Finset.mem_union_left _ he)
      · obtain ⟨p, hm, hVx⟩ := Finset.mem_biUnion.mp he
        have hNo : x ∉ U p :=
          fun hh => hu (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hm, hh⟩))
        exact hp (Finset.mem_biUnion.mpr ⟨p, hm, Finset.mem_sdiff.mpr ⟨hVx, hNo⟩⟩)
  have hLarge : finiteRegionCharge Q (base \ (excluded ∪ I.biUnion V)) = 0 := by
    rw [hE, finiteRegionCharge_sdiff_of_subset _ _ _ hPatch, hZero, hTile.charge_eq_zero, sub_zero]
  exact FiniteRegionTiling.restoreStoredArrayRoomInteriors I V U base excluded hV hFit hU hInterior (hFill hLarge)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.FiniteRegionTiling.fillAroundStoredArrayRooms_p2mProof_4b3ff87ff3c7 := @ContinuousRectangleTilings.FiniteRegionTiling.fillAroundStoredArrayRooms_p2mProof_4b3ff87ff3c7
