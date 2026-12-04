-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.actualEventNativePieces_geometry
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:45:27.10022+00:00
-- url     : https://prove2.me/submissions/6646f096-7b10-448c-b908-c6a813e8ad6b

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_0a.hex_fa.Def_RectangleTilingsStartingNativeOwnerNode
import Definitions.hex_a3.hex_d6.Def_RectangleTilingsStartingStreamEnclosure
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
import Definitions.hex_de.hex_61.Def_RectangleTilingsActualStartingSlots

/-! Exact separation of the original native terminal from its continuation. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem OpenCornerExteriorMode.fInput_subset_nativeTerminals
    (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    (openCornerArenas a s f L).footprint.finsetCells ⊆ mode.nativeTerminals a s f L := by
  cases mode <;> first | exact Finset.Subset.refl _ | exact Finset.subset_union_left

theorem OpenCornerExteriorMode.gInput_subset_nativeTerminals
    (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hMode : mode.hasExit 1) :
    (openCornerArenas a s f L).gTerminal ⊆ mode.nativeTerminals a s f L := by
  cases mode
  · simp [OpenCornerExteriorMode.hasExit] at hMode
  · simp [OpenCornerExteriorMode.hasExit] at hMode
  · exact Finset.subset_union_right
  · exact Finset.subset_union_right



end ContinuousRectangleTilings

end

/-! Literal native source footprints, trimmed G slabs and direct collars are distinct. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

theorem StartingColumnCollar.directBase_disjoint_footprint (C : StartingColumnCollar) :
    Disjoint C.directBase C.original.footprint.finsetCells := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp [StartingColumnCollar.directBase, StartingColumnCollar.face, StartingColumnCollar.corner,
    StartingColumnCollar.original, openCornerArenas, mem_openCornerRect, Nat.cast_add] at hx hy
  omega

namespace LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
  (F carrier : ι → Finset (Site 3)) (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)

theorem slotTrimmedInput_subset_raw
    (hRead : ∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val)
    (hY : ∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1)
    (hZ : ∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2)
    (t : Slot S level len start top) :
    slotTrimmedInput S level len start top F carrier C t ⊆ slotRawInput S level len start top F carrier t := by
  classical
  by_cases ht : t ∈ startingCollarSlots S level len start top
  · let v : ↥(startingCollarSlots S level len start top) := ⟨t, ht⟩
    rw [slotTrimmedInput, dif_pos ht, ← hRead v, ← (C v).directInput_union_remainingG (hY v) (hZ v)]
    exact Finset.subset_union_right
  · rw [slotTrimmedInput, dif_neg ht]

theorem slotRawInput_disjoint_sameOwner {t u : Slot S level len start top} (hne : t ≠ u)
    (hOwner : eventOwner S level len start top t = eventOwner S level len start top u) :
    Disjoint (slotRawInput S level len start top F carrier t)
      (slotRawInput S level len start top F carrier u) := by
  have hkey : t.val.1 = u.val.1 := congrArg Subtype.val hOwner
  have hFlag : t.val.2 ≠ u.val.2 :=
    fun h => hne (Subtype.ext (Prod.ext hkey h))
  cases ht : t.val.2 <;> cases hu : u.val.2
  · exact (hFlag (ht.trans hu.symm)).elim
  · simpa [slotRawInput, ht, hu, hkey] using
      (Finset.sdiff_disjoint : Disjoint (carrier u.val.1 \ F u.val.1) (F u.val.1))
  · simpa [slotRawInput, ht, hu, hkey] using
      (Finset.sdiff_disjoint : Disjoint (carrier u.val.1 \ F u.val.1) (F u.val.1)).symm
  · exact (hFlag (ht.trans hu.symm)).elim

theorem slotRawInput_subset_nativeTerminals
    (anchor : ι → Site 3) (s : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (hF : ∀ p, F p = (openCornerArenas (anchor p) (s p) (f p) (L p)).footprint.finsetCells)
    (hC : ∀ p, carrier p = (openCornerArenas (anchor p) (s p) (f p) (L p)).carrier.finsetCells)
    (hSize : ∀ p ∈ S, ∀ j, f p j ≤ L p j)
    (t : Slot S level len start top) :
    slotRawInput S level len start top F carrier t ⊆
      (eventMode S level len start top t.val.1).nativeTerminals (anchor t.val.1) (s t.val.1) (f t.val.1) (L t.val.1) := by
  let p := t.val.1
  cases ht : t.val.2
  · have hTag := eventMode_hasExit S level len start top t
    have hMode : (eventMode S level len start top p).hasExit 1 := by
      simpa [p, axis, ht, eventOwner] using hTag
    have hG := (openCornerArenas_partitions (anchor p) (s p) (f p) (L p) (hSize p (mem_tags.mp t.property).1)).gTerminal_eq
    simpa [slotRawInput, p, ht, hF, hC, hG] using
      (eventMode S level len start top p).gInput_subset_nativeTerminals (anchor p) (s p) (f p) (L p) hMode
  · simpa [slotRawInput, p, ht, hF] using
      (eventMode S level len start top p).fInput_subset_nativeTerminals (anchor p) (s p) (f p) (L p)

theorem slotRawInput_disjoint_parkedFootprint {H : ℕ} (hTop : top = start + (H : ℤ))
    (t : Slot S level len start top) (hp : t.val.1 ∈ parkedBandPorts S start H level len) :
    Disjoint (slotRawInput S level len start top F carrier t) (F t.val.1) := by
  classical
  have hh := (Finset.mem_filter.mp hp).2.2.2
  have hTag := (mem_tags.mp t.property).2.2.2
  cases ht : t.val.2
  · simpa [slotRawInput, ht] using (Finset.sdiff_disjoint : Disjoint (carrier t.val.1 \ F t.val.1) (F t.val.1))
  · simp [height, ht] at hTag
    omega

end LiteralCohortTags

end ContinuousRectangleTilings

end

/-! Read the event compiler's local support hypotheses from the protected native nodes. -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type}

theorem eq_startingSlot_of_sameOwner
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (i : ↥(startingCollarSlots S level len start top)) (t : Slot S level len start top)
    (he : eventOwner S level len start top t = eventOwner S level len start top i.val) : t = i.val := by
  let v := eventOwner S level len start top i.val
  let a : ↥(nativeNodeSlots S level len start top v) :=
    ⟨t, (mem_nativeNodeSlots S level len start top).mpr he⟩
  let b : ↥(nativeNodeSlots S level len start top v) :=
    ⟨i.val, (mem_nativeNodeSlots S level len start top).mpr rfl⟩
  have h : a = b := (startingSlot_nodeEquivUnit S level len start top i).injective (Subsingleton.elim _ _)
  exact congrArg Subtype.val h

theorem actualEventNativePieces_geometry_p2mProof_fa249b7ba90b [DecidableEq ι]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start : ℤ) (H : ℕ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (R : ↥S → HalfOpenLatticeBox 3)
    (hSize : ∀ p ∈ S, ∀ j, f p j ≤ L p j) :
    let top := start + (H : ℤ)
    let D := ↥(startingCollarSlots S level len start top)
    let own := eventOwner S level len start top
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let terminals (v : ↥S) := (eventMode S level len start top v.val).nativeTerminals
      (anchor v.val) (side v.val) (f v.val) (L v.val)
    ∀ (C : D → StartingColumnCollar) (path : Slot S level len start top → Finset (Site 3)),
      let input := slotTrimmedInput S level len start top F carrier C
      let direct (t : D) := (C t).directBase
      let parked (v : ↥S) :=
        if v.val ∈ parkedBandPorts S start H level len then F v.val else ∅
      (∀ t, (C t).original.gTerminal = slotRawInput S level len start top F carrier t.val) →
      (∀ t, (C t).original.footprint.finsetCells = F (own t.val).val) →
      (∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1) →
      (∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) →
      (∀ v, terminals v ⊆ (R v).finsetCells) →
      (∀ t, path t ⊆ (R (own t)).finsetCells ∧ Disjoint (terminals (own t)) (path t)) →
      (∀ t u, t ≠ u → own t = own u → Disjoint (path t) (path u)) →
      (∀ i, direct i ⊆ (R (own i.val)).finsetCells ∧ Disjoint (direct i) (path i.val)) →
      (∀ t, input t ∪ path t ⊆ (R (own t)).finsetCells) ∧
      (∀ i, direct i ⊆ (R (own i.val)).finsetCells) ∧
      (∀ v, parked v ⊆ (R v).finsetCells) ∧
      (∀ t u, t ≠ u → own t = own u → Disjoint (input t ∪ path t) (input u ∪ path u)) ∧
      Function.Injective (fun i : D => own i.val) ∧
      (∀ i t, own i.val = own t → Disjoint (direct i) (input t ∪ path t)) ∧
      (∀ t, Disjoint (input t ∪ path t) (parked (own t))) ∧
      (∀ i, Disjoint (direct i) (parked (own i.val))) ∧
      (∀ t, Disjoint (input t) (path t)) ∧
      Finset.univ.biUnion parked = (parkedBandPorts S start H level len).biUnion F := by
  classical
  intro top D own A F carrier terminals C path input direct parked hC hF hY hZ hTerm hPath hPathPair hDirect
  have hFoot (v : ↥S) : F v.val ⊆ terminals v :=
    (eventMode S level len start top v.val).fInput_subset_nativeTerminals
      (anchor v.val) (side v.val) (f v.val) (L v.val)
  have hRaw (t : Slot S level len start top) : input t ⊆ slotRawInput S level len start top F carrier t :=
    slotTrimmedInput_subset_raw S level len start top F carrier C hC hY hZ t
  have hInput (t : Slot S level len start top) : input t ⊆ terminals (own t) :=
    (hRaw t).trans (slotRawInput_subset_nativeTerminals S level len start top F carrier
      anchor side f L (fun _ => rfl) (fun _ => rfl) hSize t)
  have hIp (t : Slot S level len start top) : Disjoint (input t) (path t) :=
    (hPath t).2.mono_left (hInput t)
  have hParkFoot (v : ↥S) : parked v ⊆ F v.val := by
    by_cases hp : v.val ∈ parkedBandPorts S start H level len
    · simp [parked, hp]
    · simp [parked, hp]
  refine ⟨fun t => Finset.union_subset ((hInput t).trans (hTerm (own t))) (hPath t).1,
    fun i => (hDirect i).1, fun v => (hParkFoot v).trans ((hFoot v).trans (hTerm v)),
    ?_, ?_, ?_, ?_, ?_, hIp, ?_⟩
  · intro t u hne he
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, hPathPair t u hne he⟩⟩
    · exact (slotRawInput_disjoint_sameOwner S level len start top F carrier hne he).mono (hRaw t) (hRaw u)
    · exact (hPath u).2.mono_left (he ▸ hInput t)
    · exact ((hPath t).2.mono_left (he.symm ▸ hInput u)).symm
  · intro i j he
    exact Subtype.ext (eq_startingSlot_of_sameOwner S level len start top j i.val he)
  · intro i t he
    have ht := eq_startingSlot_of_sameOwner S level len start top i t he.symm
    subst t
    have hRead : input i.val = (C i).remainingG := by
      unfold input slotTrimmedInput
      rw [dif_pos i.property]
    exact Finset.disjoint_union_right.mpr ⟨hRead.symm ▸ (C i).directBase_disjoint_remainingG, (hDirect i).2⟩
  · intro t
    refine Finset.disjoint_union_left.mpr ⟨?_, ((hPath t).2.mono_left ((hParkFoot (own t)).trans (hFoot (own t)))).symm⟩
    by_cases hp : (own t).val ∈ parkedBandPorts S start H level len
    · exact (slotRawInput_disjoint_parkedFootprint S level len start top F carrier rfl t hp).mono
        (hRaw t) (hParkFoot (own t))
    · simp [parked, hp]
  · intro i
    exact ((C i).directBase_disjoint_footprint).mono_right ((hParkFoot (own i.val)).trans (show F (own i.val).val ⊆ (C i).original.footprint.finsetCells from (hF i).symm ▸ Finset.Subset.refl _))
  · ext x
    constructor
    · intro h
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h
      by_cases hp : v.val ∈ parkedBandPorts S start H level len
      · exact Finset.mem_biUnion.mpr ⟨v.val, hp, hParkFoot v hv⟩
      · simp [parked, hp] at hv
    · intro h
      obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp h
      refine Finset.mem_biUnion.mpr ⟨⟨p, (Finset.mem_filter.mp hp).1⟩, Finset.mem_univ _, ?_⟩
      simpa [parked, hp] using hxp

end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.actualEventNativePieces_geometry_p2mProof_fa249b7ba90b := @ContinuousRectangleTilings.LiteralCohortTags.actualEventNativePieces_geometry_p2mProof_fa249b7ba90b
