-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_constructedRegularEventAtlas
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:49:17.714023+00:00
-- url     : https://prove2.me/submissions/222ca651-66ed-4c30-b35f-9e05a542d438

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_22.hex_c7.Def_RectangleTilingsCohortLayoutFamily
import Definitions.hex_02.hex_0f.Def_RectangleTilingsTwoSidedCohortAtlas
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_06.hex_0d.Def_RectangleTilingsTwoSidedPhysicalTransverse
import Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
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
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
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
import Definitions.hex_a3.hex_d6.Def_RectangleTilingsStartingStreamEnclosure
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_0a.hex_fa.Def_RectangleTilingsStartingNativeOwnerNode
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_a4.hex_6e.Def_RectangleTilingsLiteralStageLimits
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
import Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_17.hex_08.Def_RectangleTilingsNativeMixedCombRegistry
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_b6.hex_b1.Def_RectangleTilingsCohortTerminalMatching
import Definitions.hex_57.hex_cc.Def_RectangleTilingsReindexRegularCharts
import Theorems.hex_fc.hex_3d.Thm_ContinuousRectangleTilings_exists_protectedNativeLeadSites_withRawRegistry
import Theorems.hex_b0.hex_07.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_actualProtectedTwoSidedCohortComb_withRawRegistry

/-! Actual bounded normal neighborhoods for the two-step lead placement. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton





theorem nativeWideLeadGuard_nested (R B : HalfOpenLatticeBox 3) (reflected : Bool) (reach : ℕ)
    (hRB : R.IsNestedIn B)
    (hRoom : if reflected then (reach : ℤ) ≤ R.lower 2 - B.lower 2 else (reach : ℤ) ≤ B.upper 2 - R.upper 2) :
    (nativeWideLeadGuard R reflected reach).IsNestedIn B := by
  intro j
  have h := hRB j
  have hp := Int.natCast_nonneg reach
  by_cases hj : j = 2
  · subst j
    cases reflected <;> simp [nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab] at hRoom ⊢ <;> omega
  · simpa [nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h





end ContinuousRectangleTilings

end

/-! Put a regular transverse comb and its literal leads back in physical axes. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings





namespace ProtectedNetworkLayout

variable {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g) (e : Fin 3 ≃ Fin 3)







theorem reindex_arm {v : V} {i : Fin 3} {side : Bool}
    (h : annularArmIndex i side ∈ L.arms v) :
    annularArmIndex (e.symm i) side ∈ (L.reindex e).arms v :=
  Finset.mem_image.mpr ⟨_, h, reindex_annularArmIndex _ _ _⟩



end ProtectedNetworkLayout

end ContinuousRectangleTilings

end

/-! Supply the actual late private-ray budget from an independent native width bound. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



theorem nativeRay_nested_of_outer_reserve
    (R G : HalfOpenLatticeBox 3) (side : Bool) (ray depth : ℕ)
    (hRay : ray ≤ depth) (hR : R.IsNestedIn G) (hOut : (nativeFarReceiver R side depth).IsNestedIn G) :
    (nativeWideLeadGuard R side ray).IsNestedIn G := by
  apply nativeWideLeadGuard_nested R G side ray hR
  have h := hOut 2
  have hp := Int.ofNat_le.mpr hRay
  cases side <;> simp [nativeFarReceiver, HalfOpenLatticeBox.axisSlab] at h ⊢ <;> omega



end ContinuousRectangleTilings

end

/-! Preserve the lead geometry while allowing clearance registers larger than each endpoint box. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton




theorem exists_protectedNativeLeadSites_in_outerGuards_withRawRegistry {V I ρ : Type} [Fintype V] [Fintype I]
    (B : HalfOpenLatticeBox 3) (raw registeredRaw guard : V → HalfOpenLatticeBox 3) (owner : I → V)
    (T minimum rawWidth stationaryWidth allocatedRay : ℕ) (old : I → Site 3) (side : I → Bool)
    (S : Finset ρ) (obstacle : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3)
    (hT : 0 < T) (hRG : ∀ v, (raw v).IsNestedIn (guard v)) (hGB : ∀ v, (guard v).IsNestedIn B)
    (hWidth : ∀ v, (registeredRaw v).upper 2 - (registeredRaw v).lower 2 ≤ (rawWidth : ℤ))
    (hShort : ∀ r ∈ S, ∀ j ≠ long r, (obstacle r).upper j - (obstacle r).lower j ≤ (stationaryWidth : ℤ))
    (hTangent : ∀ i j, j ≠ (2 : Fin 3) → (raw (owner i)).lower j ≤ (placedGridRoom T (old i)).lower j ∧
      (placedGridRoom T (old i)).upper j ≤ (raw (owner i)).upper j)
    (hBan : ∀ i j, j ≠ (2 : Fin 3) → old i j ∉ stationaryLeadBans S obstacle long T j)
    (hOld : Function.Injective fun i => old i 1)
    (hRay : minimum + (Fintype.card V * rawWidth + S.card * stationaryWidth + Fintype.card I + 1) *
      (4 * T) + 3 * T ≤ allocatedRay)
    (hOut : ∀ i, (nativeFarReceiver (raw (owner i)) (side i) allocatedRay).IsNestedIn (guard (owner i))) :
    ∃ q : I → Site 3,
      (Function.Injective fun i => q i 1) ∧ (Function.Injective fun i => q i 2) ∧
      (∀ i j, j ≠ (2 : Fin 3) → q i j = old i j) ∧
      (∀ i, q i 2 ∉ blockedCohortMeshLabels (Finset.univ : Finset V) registeredRaw T 2 ∧
        q i 2 ∉ blockedCohortMeshLabels (S.filter fun r => long r = 1) obstacle T 2) ∧
      let outer (i : I) := nativeWideLeadTube (raw (owner i)) T (q i) (side i) false
      (∀ i, (placedGridRoom T (q i)).IsNestedIn (guard (owner i)) ∧ (outer i).IsNestedIn (guard (owner i)) ∧
        (minimum : ℤ) ≤ (outer i).upper 2 - (outer i).lower 2) ∧
      (∀ i r, r ∈ S → Disjoint ((placedGridRoom T (q i)).cells ∪ (outer i).cells) (obstacle r).cells) ∧
      Pairwise fun i k => (outer i).SeparatedBy (outer k) (T : ℤ) := by
  let ray := minimum + (Fintype.card V * rawWidth + S.card * stationaryWidth + Fintype.card I + 1) * (4 * T) + 3 * T
  have hG (i : I) : (nativeWideLeadGuard (raw (owner i)) (side i) ray).IsNestedIn (guard (owner i)) :=
    nativeRay_nested_of_outer_reserve _ _ _ _ _ hRay (hRG (owner i)) (hOut i)
  have hDepth (i : I) : if side i then (ray : ℤ) ≤ (raw (owner i)).lower 2 - B.lower 2
      else (ray : ℤ) ≤ B.upper 2 - (raw (owner i)).upper 2 := by
    have h := hG i 2
    have hb := hGB (owner i) 2
    cases hs : side i <;> simp [nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, hs] at h ⊢ <;> omega
  have hRB (v : V) : (raw v).IsNestedIn B := fun j =>
    ⟨(hGB v j).1.trans (hRG v j).1, (hRG v j).2.1, (hRG v j).2.2.trans (hGB v j).2.2⟩
  obtain ⟨q, hX, hZ, hs, hb, hBG, hRayFit, hAvoid, hApart⟩ :=
    exists_protectedNativeLeadSites_withRawRegistry B raw registeredRaw owner T minimum rawWidth stationaryWidth old side
      S obstacle long hT hRB hWidth hShort hTangent hBan hOld hDepth
  refine ⟨q, hX, hZ, hs, hb, ?_, hAvoid, hApart⟩
  intro i
  have h (R : HalfOpenLatticeBox 3) (hr : R.IsNestedIn (nativeWideLeadGuard (raw (owner i)) (side i) ray)) :
      R.IsNestedIn (guard (owner i)) := fun j =>
    ⟨(hG i j).1.trans (hr j).1, (hr j).2.1, (hr j).2.2.trans (hG i j).2.2⟩
  exact ⟨h _ (hRayFit i).1, h _ (hRayFit i).2, (hBG i).2.2⟩


end ContinuousRectangleTilings

end

/-! Literal physical terminal arms of the two-sided comb. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.TwoSidedCohortComb

open RectilinearNetworkSkeleton PrivateCohortComb

variable {n : ℕ} (W : TwoSidedCohortComb n)





theorem physicalWithEntrances_has_arm (T : ℕ) (hT : 0 < T) (axis : Fin (n + 1) → Fin 3)
    (side : Fin (n + 1) → Bool) (j : Fin (n + 1)) :
    annularArmIndex (axis j) (side j) ∈ (W.physicalWithEntrances T hT axis side).arms (terminal j) :=
  Finset.mem_union_right _ (Finset.mem_singleton_self _)








end ContinuousRectangleTilings.TwoSidedCohortComb

end

/-! Combine the actual disjoint cohort layouts while retaining every literal room and link. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.ProtectedNetworkLayout

variable {Z : Type} {V E : Z → Type} {g : ℤ}
  [∀ z, Fintype (V z)] [∀ z, Fintype (E z)]







theorem sigmaFamily_arena [Fintype Z] (L : ∀ z, ProtectedNetworkLayout (V z) (E z) g)
    (hSep : Pairwise fun z u => Disjoint (L z).arena (L u).arena) :
    (sigmaFamily L hSep).arena = Finset.univ.biUnion (fun z => (L z).arena) := by
  classical
  ext x
  simp only [arena, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨z, v⟩ | ⟨z, e⟩, hx⟩
    · exact ⟨z, .inl v, hx⟩
    · exact ⟨z, .inr e, hx⟩
  · rintro ⟨z, v | e, hx⟩
    · exact ⟨.inl ⟨z, v⟩, hx⟩
    · exact ⟨.inr ⟨z, e⟩, hx⟩



end ContinuousRectangleTilings.ProtectedNetworkLayout

end

/-! The actual native and array rooms are preserved in the common cohort layout. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open PrivateCohortComb RectilinearNetworkSkeleton

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)








variable (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
  (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
    ↥(cohortCombMembers S level len start top z))
  (side : Slot S level len start top → Bool)



















variable {S level len start top W order side}
  {q : Slot S level len start top → Site 3} {array : Cut S level len start top → Site 3}
  (hRead : ∀ z j, (W z).roomSite (terminal j) =
    reindexSite cohortRoutingAxes ((order z j).val.elim q array))

include hRead

private theorem cohortPlacedRoom_eq (T : ℕ) (hT : 0 < T) (z : Cut S level len start top)
    (j : Fin (CohortSize S level len start top z + 1)) :
    let L := twoSidedCohortLayout S level len start top W order side T hT z
    L.room (terminal j) = placedGridRoom T ((order z j).val.elim q array) ∧
      L.roomCore (terminal j) = placedGridCore T ((order z j).val.elim q array) := by
  intro L
  constructor
  · change (placedGridRoom T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hRead]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridRoom]
  · change (placedGridCore T ((W z).roomSite (terminal j))).reindex cohortRoutingAxes.symm = _
    rw [hRead]
    apply HalfOpenLatticeBox.ext <;> funext k <;>
      simp [HalfOpenLatticeBox.reindex, reindexSite_apply, placedGridCore]

theorem commonTwoSidedCohortLayout_nativeRoom (T : ℕ) (hT : 0 < T)
    (hDisjoint : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena)
    (t : Slot S level len start top) :
    let L := commonTwoSidedCohortLayout S level len start top W order side T hT hDisjoint
    let v := cohortNativeRoom S level len start top order t
    L.room v = placedGridRoom T (q t) ∧ L.roomCore v = placedGridCore T (q t) ∧
      annularArmIndex 2 (side t) ∈ L.arms v := by
  intro L v
  let z := slotCohortCut S level len start top t
  let j := cohortNativeIndex S level len start top order t
  have hTag : (order z j).val = .inl t := by
    unfold j cohortNativeIndex
    rw [Equiv.apply_symm_apply]
  have hRoom := cohortPlacedRoom_eq (side := side) hRead T hT z j
  rw [hTag] at hRoom
  refine ⟨hRoom.1, hRoom.2, ?_⟩
  let ss (k : Fin (CohortSize S level len start top z + 1)) := (order z k).val.elim side (fun _ => false)
  have hArm := ((W z).physicalWithEntrances T hT (fun _ => cohortRoutingAxes.symm 2) ss).reindex_arm
    cohortRoutingAxes.symm ((W z).physicalWithEntrances_has_arm T hT (fun _ => cohortRoutingAxes.symm 2) ss j)
  have hSide : ss j = side t := by simp [ss, hTag]
  change annularArmIndex 2 (side t) ∈ ((W z).physicalTransverse T hT cohortRoutingAxes ss).arms (terminal j)
  simpa only [Equiv.symm_symm, Equiv.apply_symm_apply, hSide, TwoSidedCohortComb.physicalTransverse] using hArm

theorem commonTwoSidedCohortLayout_outputRoom (T : ℕ) (hT : 0 < T)
    (hDisjoint : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena)
    (z : Cut S level len start top) :
    let L := commonTwoSidedCohortLayout S level len start top W order side T hT hDisjoint
    let v := cohortOutputRoom S level len start top order z
    L.room v = placedGridRoom T (array z) ∧ L.roomCore v = placedGridCore T (array z) := by
  intro L v
  let j := cohortOutputIndex S level len start top order z
  have hTag : (order z j).val = .inr z := by
    unfold j cohortOutputIndex
    rw [Equiv.apply_symm_apply]
  have hRoom := cohortPlacedRoom_eq (side := side) hRead T hT z j
  rw [hTag] at hRoom
  exact hRoom

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Literal cuts and positive lattice gaps for the regular cohort atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



theorem placedGridRoom_separated_of_distinct_sites (T : ℕ) (hT : 0 < T)
    {p q : Site 3} (h : p ≠ q) :
    (placedGridRoom T p).SeparatedBy (placedGridRoom T q) (T : ℤ) := by
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ q j := by
    by_contra! he
    exact h (funext he)
  have hp : 0 < gridPitch T := by unfold gridPitch; positivity
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have h := mul_le_mul_of_nonneg_right (show p j + 1 ≤ q j by omega) hp.le
    rw [add_mul, one_mul] at h
    exact ⟨j, Or.inl (by change p j * gridPitch T + 3 * (T : ℤ) + T ≤ q j * gridPitch T
                         linarith [show gridPitch T = 4 * (T : ℤ) from rfl])⟩
  · have h := mul_le_mul_of_nonneg_right (show q j + 1 ≤ p j by omega) hp.le
    rw [add_mul, one_mul] at h
    exact ⟨j, Or.inr (by change q j * gridPitch T + 3 * (T : ℤ) + T ≤ p j * gridPitch T
                         linarith [show gridPitch T = 4 * (T : ℤ) from rfl])⟩

theorem ProtectedNetworkLayout.rooms_separated_of_grid_sites {V E : Type} {T : ℕ}
    (L : ProtectedNetworkLayout V E (T : ℤ)) (hT : 0 < T)
    (p : V → Site 3) (hSites : ∀ v, L.room v = placedGridRoom T (p v)) :
    Pairwise fun v u => (L.room v).SeparatedBy (L.room u) (T : ℤ) := by
  intro v u hn
  rw [hSites v, hSites u]
  apply placedGridRoom_separated_of_distinct_sites T hT
  intro hp
  have hBox : L.room v = L.room u := by rw [hSites v, hSites u, hp]
  have hd := L.outer_disjoint (show (Sum.inl v : V ⊕ E) ≠ Sum.inl u from
    fun h => hn (Sum.inl.inj h))
  change Disjoint (L.room v).finsetCells (L.room u).finsetCells at hd
  have hAnchor : (L.room v).lower ∈ (L.room v).finsetCells := by
    apply ((L.room v).mem_finsetCells_iff _).mpr
    intro j
    refine ⟨le_rfl, ?_⟩
    rw [hSites v]
    have ht := Int.natCast_pos.mpr hT
    simp only [placedGridRoom]
    omega
  exact Finset.disjoint_left.mp hd hAnchor (by rw [← hBox]; exact hAnchor)

namespace LiteralCohortTags

open PrivateCohortComb

variable {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}
  (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
  (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
    ↥(cohortCombMembers S level len start top z))
  (side : Slot S level len start top → Bool)



theorem commonTwoSidedCohortLayout_avoids (T : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena)
    (R : HalfOpenLatticeBox 3)
    (hAvoid : ∀ z, Disjoint ((W z).physical T hT).arena (R.reindex cohortRoutingAxes).finsetCells) :
    Disjoint (commonTwoSidedCohortLayout S level len start top W order side T hT hPair).arena R.finsetCells := by
  classical
  unfold commonTwoSidedCohortLayout
  rw [ProtectedNetworkLayout.sigmaFamily_arena]
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨z, _, hZ⟩ := Finset.mem_biUnion.mp hx
  have ht := disjoint_reindexRegion cohortRoutingAxes.symm (hAvoid z)
  rw [← twoSidedCohortLayout_arena S level len start top W order side T hT z,
    HalfOpenLatticeBox.reindex_finsetCells, reindexRegion_symm_reindex] at ht
  exact Finset.disjoint_left.mp ht hZ hy

theorem commonTwoSidedCohortLayout_within (T fat : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena)
    (B grid : HalfOpenLatticeBox 3)
    (hGrid : ∀ j, (B.reindex cohortRoutingAxes).lower j + (fat : ℤ) ≤ grid.lower j * gridPitch T ∧
      grid.upper j * gridPitch T + (fat : ℤ) ≤ (B.reindex cohortRoutingAxes).upper j)
    (hFits : ∀ z, ((W z).physical T hT).arena ⊆
      (stretchedLatticeBox (fun _ t => t * gridPitch T) grid).finsetCells) :
    (commonTwoSidedCohortLayout S level len start top W order side T hT hPair).arena ⊆
      (⟨fun j => B.lower j + (fat : ℤ), fun j => B.upper j - (fat : ℤ)⟩ :
        HalfOpenLatticeBox 3).finsetCells := by
  classical
  unfold commonTwoSidedCohortLayout
  rw [ProtectedNetworkLayout.sigmaFamily_arena]
  intro x hx
  obtain ⟨z, _, hZ⟩ := Finset.mem_biUnion.mp hx
  rw [twoSidedCohortLayout_arena, mem_reindexRegion] at hZ
  have h := ((stretchedLatticeBox (fun _ t => t * gridPitch T) grid).mem_finsetCells_iff _).mp
    (hFits z hZ)
  apply (HalfOpenLatticeBox.mem_finsetCells_iff _ x).mpr
  intro j
  have hb := hGrid (cohortRoutingAxes.symm j)
  have hh := h (cohortRoutingAxes.symm j)
  simp only [HalfOpenLatticeBox.reindex, reindexSite_apply, Equiv.apply_symm_apply] at hb
  change grid.lower (cohortRoutingAxes.symm j) * gridPitch T ≤
      ((reindexSite cohortRoutingAxes.symm).symm x) (cohortRoutingAxes.symm j) ∧
    ((reindexSite cohortRoutingAxes.symm).symm x) (cohortRoutingAxes.symm j) <
      grid.upper (cohortRoutingAxes.symm j) * gridPitch T at hh
  have he : ((reindexSite cohortRoutingAxes.symm).symm x) (cohortRoutingAxes.symm j) = x j := by
    change x (cohortRoutingAxes (cohortRoutingAxes.symm j)) = x j
    rw [Equiv.apply_symm_apply]
  rw [he] at hh
  change B.lower j + (fat : ℤ) ≤ x j ∧ x j < B.upper j - (fat : ℤ)
  omega

theorem commonTwoSidedCohortLayout_roomSites (T : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena)
    (v : CohortRooms S level len start top) :
    (commonTwoSidedCohortLayout S level len start top W order side T hT hPair).room v =
      placedGridRoom T (reindexSite cohortRoutingAxes.symm ((W v.1).roomSite v.2)) := rfl

theorem commonTwoSidedCohortLayout_rooms_separated (T : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena) :
    Pairwise fun v u => ((commonTwoSidedCohortLayout S level len start top W order side T hT hPair).room v).SeparatedBy
      ((commonTwoSidedCohortLayout S level len start top W order side T hT hPair).room u) (T : ℤ) :=
  (commonTwoSidedCohortLayout S level len start top W order side T hT hPair).rooms_separated_of_grid_sites hT
    (fun v => reindexSite cohortRoutingAxes.symm ((W v.1).roomSite v.2))
    (commonTwoSidedCohortLayout_roomSites W order side T hT hPair)

theorem commonTwoSidedCohortLayout_meshEndpoints (T : ℕ) (hT : 0 < T)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena) :
    let L := commonTwoSidedCohortLayout S level len start top W order side T hT hPair
    (∀ v j, ((T : ℤ) ∣ (L.room v).lower j) ∧ ((T : ℤ) ∣ (L.room v).upper j) ∧
      ((T : ℤ) ∣ (L.roomCore v).lower j) ∧ ((T : ℤ) ∣ (L.roomCore v).upper j)) ∧
    ∀ t j, ((T : ℤ) ∣ (L.corridor t).lower j) ∧ ((T : ℤ) ∣ (L.corridor t).upper j) ∧
      ((T : ℤ) ∣ (L.corridorCore t).lower j) ∧ ((T : ℤ) ∣ (L.corridorCore t).upper j) :=
  ⟨fun v j => (twoSidedCohortLayout_meshEndpoints W order side T hT v.1).1 v.2 j,
    fun t j => (twoSidedCohortLayout_meshEndpoints W order side T hT t.1).2 t.2 j⟩

end LiteralCohortTags

end ContinuousRectangleTilings

end

/-! Collect the actual numerical and physical atlas data from the selected guarded cohort combs. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton PrivateCohortComb

theorem actualTwoSidedEventAtlas_readback {ι σ : Type} [Fintype σ]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B grid : HalfOpenLatticeBox 3) (T fat : ℕ) (hT : 0 < T)
    (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
    (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
      ↥(cohortCombMembers S level len start top z))
    (q : Slot S level len start top → Site 3) (side : Slot S level len start top → Bool)
    (array : Cut S level len start top → Site 3)
    (raw : ↥S → HalfOpenLatticeBox 3) (rawGuard : ℕ) (stationary : σ → HalfOpenLatticeBox 3)
    (hPair : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena) :
    let e := cohortRoutingAxes
    let L := commonTwoSidedCohortLayout S level len start top W order side T hT hPair
    let own := eventOwner S level len start top
    let tube (t : Slot S level len start top) := nativeWideLeadTube (raw (own t)) T (q t) (side t) false
    let I := (Finset.univ : Finset ↥S).disjSum (Finset.univ : Finset σ)
    let boxes : ↥S ⊕ σ → HalfOpenLatticeBox 3 :=
      Sum.elim (fun v => paletteHalo (raw v) (rawGuard + 1)) (fun p => paletteHalo (stationary p) 1)
    (∀ z j, (W z).roomSite (terminal j) = reindexSite e ((order z j).val.elim q array)) →
    (∀ j, (B.reindex e).lower j + (fat : ℤ) ≤ grid.lower j * gridPitch T ∧
      grid.upper j * gridPitch T + (fat : ℤ) ≤ (B.reindex e).upper j) →
    (∀ z, ((W z).physical T hT).arena ⊆
      (stretchedLatticeBox (fun _ t => t * gridPitch T) grid).finsetCells) →
    (∀ z, Disjoint ((W z).physical T hT).arena
      (I.biUnion fun p => ((boxes p).reindex e).finsetCells)) →
    (∀ z t, Disjoint ((W z).physical T hT).arena ((tube t).reindex e).finsetCells) →
    (L.arena ⊆ (⟨fun j => B.lower j + (fat : ℤ), fun j => B.upper j - (fat : ℤ)⟩ :
        HalfOpenLatticeBox 3).finsetCells) ∧
    (∀ v j, ((T : ℤ) ∣ (L.room v).lower j) ∧ ((T : ℤ) ∣ (L.room v).upper j) ∧
      ((T : ℤ) ∣ (L.roomCore v).lower j) ∧ ((T : ℤ) ∣ (L.roomCore v).upper j)) ∧
    (∀ t j, ((T : ℤ) ∣ (L.corridorCore t).lower j) ∧ ((T : ℤ) ∣ (L.corridorCore t).upper j)) ∧
    (∀ p, Disjoint L.arena (paletteHalo (raw p) (rawGuard + 1)).finsetCells) ∧
    (∀ p, Disjoint L.arena (paletteHalo (stationary p) 1).finsetCells) ∧
    (Pairwise fun v u => (L.room v).SeparatedBy (L.room u) (T : ℤ)) ∧
    (∀ t, let v := cohortNativeRoom S level len start top order t
      L.room v = placedGridRoom T (q t) ∧ L.roomCore v = placedGridCore T (q t) ∧
        annularArmIndex 2 (side t) ∈ L.arms v) ∧
    (∀ z, L.roomCore (cohortOutputRoom S level len start top order z) = placedGridCore T (array z)) ∧
    ∀ t, Disjoint L.arena (tube t).finsetCells := by
  classical
  intro e L own tube I boxes hRead hGrid hFit hAvoid hTube
  obtain ⟨hRoom, hCorr⟩ := commonTwoSidedCohortLayout_meshEndpoints W order side T hT hPair
  have hBox (p : ↥S ⊕ σ) (hp : p ∈ I) : Disjoint L.arena (boxes p).finsetCells :=
    commonTwoSidedCohortLayout_avoids W order side T hT hPair (boxes p)
      (fun z => (hAvoid z).mono_right (fun x hx => Finset.mem_biUnion.mpr ⟨p, hp, hx⟩))
  refine ⟨commonTwoSidedCohortLayout_within W order side T fat hT hPair B grid hGrid hFit,
    hRoom, fun t j => (hCorr t j).2.2, ?_, ?_,
    commonTwoSidedCohortLayout_rooms_separated W order side T hT hPair,
    commonTwoSidedCohortLayout_nativeRoom hRead T hT hPair,
    (fun z => (commonTwoSidedCohortLayout_outputRoom hRead T hT hPair z).2), ?_⟩
  · intro p
    exact hBox (.inl p) (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _))
  · intro p
    exact hBox (.inr p) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))
  · intro t
    exact commonTwoSidedCohortLayout_avoids W order side T hT hPair (tube t) (fun z => hTube z t)

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Select the physical leads, private array rooms, and common regular cohort network. -/
set_option autoImplicit false
set_option maxHeartbeats 7600000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton PrivateCohortComb

private theorem exact_cells_in_halo (B : HalfOpenLatticeBox 3) : B.cells ⊆ (paletteHalo B 1).cells := by
  intro x hx j
  have h := hx j
  change B.lower j - 1 ≤ x j ∧ x j < B.upper j + 1
  omega

/-- The normal lead positions are chosen after the actual native
receivers have been fixed. Their original tangent labels are retained.
The same protected registry is used for every ordinary cohort and array room. -/
theorem exists_constructedRegularEventAtlas_p2mProof_62f51c92a71d {ι σ : Type} [Fintype σ]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (R guard : ↥S → HalfOpenLatticeBox 3)
    (stationary : σ → HalfOpenLatticeBox 3) (long : σ → Fin 3)
    (mesh chartFat minimum rawWidth rawGuard stationaryWidth allocatedRay roomMargin : ℕ) (hMesh : 0 < mesh)
    (old : Slot S level len start top → Site 3) (side : Slot S level len start top → Bool)
    (compartment : Cut S level len start top → HalfOpenLatticeBox 3) :
    let own := eventOwner S level len start top
    let rawHalo (v : ↥S) := paletteHalo (R v) (rawGuard + 1)
    let statHalo (p : σ) := paletteHalo (stationary p) 1
    let O := (Finset.univ : Finset σ)
    let nSlots := Fintype.card (Slot S level len start top)
    let nCuts := Fintype.card (Cut S level len start top)
    let size := max rawWidth stationaryWidth
    let nObs := Fintype.card ↥S + Fintype.card σ
    let deck := nCuts + nObs * size + nSlots * rawWidth + (nSlots + nCuts)
    let spine := 1 + nObs * size + (nSlots + nCuts)
    let reserve (j : Fin 3) := if j = 0 then deck else if j = 2 then spine else 0
    let inset := (chartFat : ℤ) + gridPitch mesh
    let compliant (Q : HalfOpenLatticeBox 3) :=
      ∀ j, B.lower j + inset ≤ Q.lower j ∧ Q.upper j + inset ≤ B.upper j
    (∀ v, (R v).IsNestedIn (guard v)) → (∀ v, (guard v).IsNestedIn B) →
    (∀ v j, (rawHalo v).upper j - (rawHalo v).lower j ≤ (rawWidth : ℤ)) →
    (∀ p j, j ≠ long p → (statHalo p).upper j - (statHalo p).lower j ≤ (stationaryWidth : ℤ)) →
    (∀ t j, j ≠ (2 : Fin 3) → (R (own t)).lower j ≤ (placedGridRoom mesh (old t)).lower j ∧
      (placedGridRoom mesh (old t)).upper j ≤ (R (own t)).upper j) →
    (∀ t j, j ≠ (2 : Fin 3) → old t j ∉ stationaryLeadBans O statHalo long mesh j) →
    Function.Injective (fun t => old t 1) →
    minimum + (Fintype.card ↥S * rawWidth + Fintype.card σ * stationaryWidth + nSlots + 1) *
      (4 * mesh) + 3 * mesh ≤ allocatedRay →
    (∀ t, (nativeFarReceiver (R (own t)) (side t) allocatedRay).IsNestedIn (guard (own t))) →
    inset ≤ (minimum : ℤ) →
    (∀ t, if side t then B.lower 2 + inset ≤ (guard (own t)).lower 2
      else (guard (own t)).upper 2 + inset ≤ B.upper 2) →
    (∀ t j, j ≠ (2 : Fin 3) → B.lower j + inset ≤ (placedGridRoom mesh (old t)).lower j ∧
      (placedGridRoom mesh (old t)).upper j + inset ≤ B.upper j) →
    (∀ j, 2 * (chartFat : ℤ) + ((reserve j : ℤ) + 2) * gridPitch mesh ≤ B.upper j - B.lower j) →
    (∀ z, compliant (compartment z)) →
    (∀ z j, 2 * (roomMargin : ℤ) + ((nCuts : ℤ) + (nObs * size + nSlots : ℕ) + 3) * gridPitch mesh ≤
      (compartment z).upper j - (compartment z).lower j) →
    ∃ (q : Slot S level len start top → Site 3) (array : Cut S level len start top → Site 3)
      (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
      (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃ ↥(cohortCombMembers S level len start top z))
      (hPair : Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena),
    let layout := commonTwoSidedCohortLayout S level len start top W order side mesh hMesh hPair
    let tube (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (side t) false
    (∀ t j, j ≠ (2 : Fin 3) → q t j = old t j) ∧
    (∀ z j, (W z).roomSite (terminal j) = reindexSite cohortRoutingAxes ((order z j).val.elim q array)) ∧
    (∀ z j, (compartment z).lower j + (roomMargin : ℤ) ≤ (placedGridRoom mesh (array z)).lower j ∧
      (placedGridRoom mesh (array z)).upper j + (roomMargin : ℤ) ≤ (compartment z).upper j) ∧
    (layout.arena ⊆ (⟨fun j => B.lower j + (chartFat : ℤ), fun j => B.upper j - (chartFat : ℤ)⟩ :
      HalfOpenLatticeBox 3).finsetCells) ∧
    (∀ v, Disjoint layout.arena (rawHalo v).finsetCells) ∧ (∀ p, Disjoint layout.arena (statHalo p).finsetCells) ∧
    (∀ t, (tube t).IsNestedIn (guard (own t))) ∧
    (∀ t, (minimum : ℤ) ≤ (nativeWideLeadEnds (R (own t)) mesh (q t) (side t)).2 -
      (nativeWideLeadEnds (R (own t)) mesh (q t) (side t)).1) ∧
    (∀ t, Disjoint layout.arena (tube t).finsetCells) ∧
    (∀ t p, Disjoint (tube t).cells (stationary p).cells) ∧
    Pairwise fun t u => Disjoint (tube t).finsetCells (tube u).finsetCells := by
  classical
  intro own rawHalo statHalo O nSlots nCuts size nObs deck spine reserve inset compliant
    hRG hGB hRaw hStat hTang hBan hInj hRay hRayFit hMin hNormal hTangentInset hAmbient hComp hCompWidth
  obtain ⟨q, hX, _, hSame, hQRay, hOuter, hAvoid, hApart⟩ :=
    exists_protectedNativeLeadSites_in_outerGuards_withRawRegistry B R rawHalo guard own mesh minimum rawWidth stationaryWidth
      allocatedRay old side O statHalo long hMesh hRG hGB (fun v => hRaw v 2) (fun p _ => hStat p)
      hTang hBan hInj (by simpa only [O, Finset.card_univ, nSlots] using hRay) hRayFit
  let tube (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (side t) false
  have hQ (t : Slot S level len start top) : compliant (placedGridRoom mesh (q t)) := by
    intro j
    by_cases hj : j = 2
    · subst j
      have hNext := (hOuter t).1 2
      have hV := hRG (own t) 2
      have hA := hGB (own t) 2
      have hFar := hNormal t
      have hLen := (hOuter t).2.2
      change (minimum : ℤ) ≤ (tube t).upper 2 - (tube t).lower 2 at hLen
      change B.lower 2 + inset ≤ (placedGridRoom mesh (q t)).lower 2 ∧
        (placedGridRoom mesh (q t)).upper 2 + inset ≤ B.upper 2
      cases s : side t
      all_goals
        simp only [tube, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab,
          s, Bool.false_eq_true, if_false, if_true, Function.update_self] at hLen hFar
        omega
    · have h := hTangentInset t j hj
      change B.lower j + inset ≤ (placedGridRoom mesh (q t)).lower j ∧
        (placedGridRoom mesh (q t)).upper j + inset ≤ B.upper j
      simpa only [placedGridRoom, hSame t j hj] using h
  have hTang0 (t : Slot S level len start top) :
      (R (own t)).lower 0 ≤ (placedGridRoom mesh (q t)).lower 0 ∧
      (placedGridRoom mesh (q t)).upper 0 ≤ (R (own t)).upper 0 := by
    simpa only [placedGridRoom, hSame t 0 (by decide)] using hTang t 0 (by decide)
  obtain ⟨grid, hGrid, array, W, order, hLabel, hArray, hGridFit, hPair, hRegistry, hTube⟩ :=
    exists_actualProtectedTwoSidedCohortComb_withRawRegistry S level len start top B mesh chartFat roomMargin rawWidth
      stationaryWidth hMesh R rawHalo own old q side compartment O statHalo long
      (fun v j => by
        have h := hRaw v j
        simp [rawHalo, paletteHalo] at h
        omega)
      hRaw (fun p _ => hStat p) hSame hX (fun t => hBan t 1 (by decide)) hQRay hTang0
      (by simpa only [Finset.card_disjSum, O, Finset.card_univ, nSlots, nCuts, nObs, size, deck, spine, reserve]
        using hAmbient) (by simpa only [compliant, inset, add_assoc] using hQ)
      (by simpa only [compliant, inset, add_assoc] using hComp)
      (by simpa only [Finset.card_disjSum, O, Finset.card_univ, nSlots, nCuts, nObs, size] using hCompWidth)
  have hRegistry' (z : Cut S level len start top) :
      Disjoint ((W z).physical mesh hMesh).arena
        (((Finset.univ : Finset ↥S).disjSum (Finset.univ : Finset σ)).biUnion fun p =>
          (((Sum.elim rawHalo statHalo p).reindex cohortRoutingAxes).finsetCells)) := by
    simpa only [O] using hRegistry z
  obtain ⟨hInset, _, _, hRR, hSS, _, _, _, hTube'⟩ :=
    actualTwoSidedEventAtlas_readback S level len start top B grid mesh chartFat hMesh W order q side array R rawGuard stationary
      hPair hLabel hGrid hGridFit hRegistry' hTube
  refine ⟨q, array, W, order, hPair, hSame, hLabel, hArray, hInset, hRR, hSS,
    (fun t => (hOuter t).2.1), ?_, hTube', ?_, ?_⟩
  · intro t
    simpa only [tube, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_self] using (hOuter t).2.2
  · intro t p
    exact ((hAvoid t p (Finset.mem_univ p)).mono Set.subset_union_right (exact_cells_in_halo _))
  · intro t u hne
    exact (hApart hne).disjoint_finsetCells (Int.natCast_nonneg _)

end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_constructedRegularEventAtlas_p2mProof_62f51c92a71d := @ContinuousRectangleTilings.LiteralCohortTags.exists_constructedRegularEventAtlas_p2mProof_62f51c92a71d
