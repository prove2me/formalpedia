-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.selectedEventBody_geometry
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:04:22.353378+00:00
-- url     : https://prove2.me/submissions/6bc300b0-95d8-49cf-8adf-7e096553e13a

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
import Definitions.hex_de.hex_61.Def_RectangleTilingsActualStartingSlots
import Definitions.hex_3a.hex_fa.Def_RectangleTilingsStartingDirectGuardEnclosure
import Definitions.hex_82.hex_bf.Def_RectangleTilingsJointNativeOwnerReceivers
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Theorems.hex_45.hex_76.Thm_ContinuousRectangleTilings_LiteralCohortTags_selectedReceiverNativeGeometry
import Theorems.hex_92.hex_6d.Thm_ContinuousRectangleTilings_LiteralCohortTags_actualEventNativePieces_geometry
import Theorems.hex_b4.hex_e5.Thm_ContinuousRectangleTilings_LiteralCohortTags_actualEventArena_geometry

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

/-! A direct starting collar belongs to the unique literal G branch. -/
set_option autoImplicit false
set_option maxHeartbeats 2850000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)







/-- The selected starting collar trims precisely the literal physical G
complement in the refined compiler's input convention. -/
theorem startingSlot_originalG_eq_slotRawInput
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (w u : ↥(startingCollarSlots S level len start top) → Fin 2 → ℕ)
    (hFit : ∀ p ∈ S, ∀ j, f p j ≤ L p j)
    (t : ↥(startingCollarSlots S level len start top)) :
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let p := t.val.val.1
    let C : StartingColumnCollar := ⟨anchor p, side p, f p, L p, w t, u t⟩
    C.original.gTerminal = slotRawInput S level len start top F carrier t.val := by
  intro A F carrier p C
  have h := ((mem_startingCollarSlots S level len start top).mp t.property).1
  have hp : p ∈ S := (mem_tags.mp t.val.property).1
  have hEq := (openCornerArenas_partitions (anchor p) (side p) (f p) (L p) (hFit p hp)).gTerminal_eq
  change (A p).gTerminal = if t.val.val.2 then F p else carrier p \ F p
  simp only [h, Bool.false_eq_true, if_false]
  exact hEq

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Exact projected partition for a native starting receiver. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Adding the two complete periodic cores to the original G terminal
recovers the full direct collar together with the two ordinary G pieces. -/
theorem StartingColumnCollar.gTerminal_union_directCore (C : StartingColumnCollar)
    (hY : C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1)
    (hZ : C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    C.original.gTerminal ∪ C.directCore = C.directBase ∪ C.remainingG := by
  rw [← C.directInput_union_remainingG hY hZ]
  calc
    (C.directInput ∪ C.remainingG) ∪ C.directCore =
        (C.directInput ∪ C.directCore) ∪ C.remainingG := by ac_rfl
    _ = C.directBase ∪ C.remainingG := by
      rw [directInput, Finset.sdiff_union_of_subset C.directCore_subset]



end ContinuousRectangleTilings

end

/-! Read the literal original footprint and periodic carrier from each actual native enclosure. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags

theorem existsUnique_startingCollarSlot_of_owner {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (v : ↥S) (hMode : eventMode S level len start top v.val = .startingParked) :
    ∃! t : ↥(startingCollarSlots S level len start top), eventOwner S level len start top t.val = v := by
  have hExit : (eventMode S level len start top v.val).hasExit 1 := by
    simp [hMode, OpenCornerExteriorMode.hasExit]
  obtain ⟨hOn, _, _⟩ := nativeNodeSlots_modes S level len start top v
  obtain ⟨t, ht⟩ := (hOn 1).mp hExit
  have hOwn : eventOwner S level len start top t.val = v :=
    (mem_nativeNodeSlots S level len start top).mp t.property
  have hStart : t.val.val.2 = false := by
    cases he : t.val.val.2
    · rfl
    · simp [LiteralCohortTags.axis, he] at ht
  have hVal : t.val.val.1 = v.val := congrArg Subtype.val hOwn
  let i : ↥(startingCollarSlots S level len start top) := ⟨t.val, (mem_startingCollarSlots S level len start top).mpr
    ⟨hStart, hVal ▸ hMode⟩⟩
  refine ⟨i, hOwn, ?_⟩
  intro j hj
  apply Subtype.ext
  exact eventOwner_axis_injective S level len start top j.val i.val (hj.trans hOwn.symm)
    ((startingSlot_axis S level len start top j).trans (startingSlot_axis S level len start top i).symm)





end ContinuousRectangleTilings

end

/-! Literal native source footprints, trimmed G slabs and direct collars are distinct. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings



namespace LiteralCohortTags

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
  (F carrier : ι → Finset (Site 3)) (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)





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



end LiteralCohortTags

end ContinuousRectangleTilings

end

/-! One exact guard condition for every ordinary and direct port source in the common event atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open StartingColumnCollar

theorem startingSlot_of_same_owner {ι : Type} (S : Finset ι)
    (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (d : ↥(startingCollarSlots S level len start top)) (t : Slot S level len start top)
    (hOwner : eventOwner S level len start top t = eventOwner S level len start top d.val) :
    t = d.val := by
  apply eventOwner_axis_injective S level len start top t d.val hOwner
  rw [startingSlot_axis]
  have hm := eventMode_hasExit S level len start top t
  have hStart : eventMode S level len start top (eventOwner S level len start top d.val).val = .startingParked :=
    ((mem_startingCollarSlots S level len start top).mp d.property).2
  rw [hOwner, hStart] at hm
  exact hm

/-- The global starting-source guard follows from the same-owner term,
the clipped halo in its actual receiver, and disjointness of all other
native and regular pieces. The actual G tag is the only tag of a starting
owner, so no extra local pair-separation hypothesis is needed. -/
theorem startingGuard_avoids_actualCohortArenas {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (R : ↥S → HalfOpenLatticeBox 3) (guard clear : ℤ)
    (F carrier : ι → Finset (Site 3))
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
    (path : Slot S level len start top → Finset (Site 3))
    (late : Cut S level len start top → Finset (Site 3))
    (hR : ∀ v, (R v).finsetCells ⊆ B.finsetCells)
    (hRPair : Pairwise fun v w => Disjoint (R v).finsetCells (R w).finsetCells)
    (hPath : ∀ t, slotTrimmedInput S level len start top F carrier C t ∪ path t ⊆
      (R (eventOwner S level len start top t)).finsetCells)
    (hDirect : ∀ d, (C d).directBase ⊆ (R (eventOwner S level len start top d.val)).finsetCells)
    (hLate : ∀ z v, Disjoint (late z) (R v).finsetCells)
    (hLateIn : ∀ z, late z ⊆ B.finsetCells) :
    let own := eventOwner S level len start top
    let D := ↥(startingCollarSlots S level len start top)
    let arena (z : Cut S level len start top) :=
      (groups S level len start top z).biUnion (slotTrimmedInput S level len start top F carrier C) ∪
        ((Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪ late z)
    (∀ d : D, ∀ Q : HalfOpenLatticeBox 3, Q.finsetCells ⊆ (C d).directBase →
      (∀ j, Q.lower j < Q.upper j) →
      (if (C d).reflected 0 then Q.upper 0 + clear ≤ (C d).original.footprint.lower 0
        else (C d).original.footprint.upper 0 + clear ≤ Q.lower 0) →
      (Q.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆ (R (own d.val)).finsetCells ∧
      Disjoint ((C d).remainingG ∪ path d.val) (Q.guardNeighborhood guard).finsetCells) →
    ∀ d : D, ∀ Q : HalfOpenLatticeBox 3, Q.finsetCells ⊆ (C d).directBase →
      (∀ j, Q.lower j < Q.upper j) →
      (if (C d).reflected 0 then Q.upper 0 + clear ≤ (C d).original.footprint.lower 0
        else (C d).original.footprint.upper 0 + clear ≤ Q.lower 0) →
      (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
        (∀ e ≠ d, Disjoint (C e).directBase (Q.guardNeighborhood guard).finsetCells) := by
  classical
  intro own D arena hLocal d Q hFit hPos hClear
  obtain ⟨hClip, hSame⟩ := hLocal d Q hFit hPos hClear
  let halo := (Q.guardNeighborhood guard).finsetCells
  have hOther (U : Finset (Site 3)) (hUb : U ⊆ B.finsetCells)
      (hUR : Disjoint U (R (own d.val)).finsetCells) : Disjoint U halo :=
    Finset.disjoint_left.mpr fun x hx hq =>
      Finset.disjoint_left.mp hUR hx (hClip (Finset.mem_inter.mpr ⟨hq, hUb hx⟩))
  have hAt (t : Slot S level len start top) :
      Disjoint (slotTrimmedInput S level len start top F carrier C t ∪ path t) halo := by
    by_cases he : own t = own d.val
    · have ht := startingSlot_of_same_owner S level len start top d t he
      subst t
      simpa only [slotTrimmedInput, dif_pos d.property] using hSame
    · exact hOther _ ((hPath t).trans (hR (own t))) ((hRPair he).mono_left (hPath t))
  constructor
  · intro z
    apply Finset.disjoint_left.mpr
    intro x hx hq
    change x ∈ (groups S level len start top z).biUnion (slotTrimmedInput S level len start top F carrier C) ∪
      ((Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪ late z) at hx
    rcases Finset.mem_union.mp hx with hi | hx
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hi
      exact Finset.disjoint_left.mp (hAt t) (Finset.mem_union_left _ ht) hq
    · rcases Finset.mem_union.mp hx with hp | hl
      · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hp
        exact Finset.disjoint_left.mp (hAt t.val) (Finset.mem_union_right _ ht) hq
      · exact Finset.disjoint_left.mp (hOther _ (hLateIn z) (hLate z _)) hl hq
  · intro e he
    have hne : own e.val ≠ own d.val := fun eq =>
      he (Subtype.ext (startingSlot_of_same_owner S level len start top d e.val eq))
    exact hOther _ ((hDirect e).trans (hR _)) ((hRPair hne).mono_left (hDirect e))

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! The selected native omissions have exactly the physical terminal, path and inserted collar ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

theorem StartingColumnCollar.terminal_and_directCore_eq (C : StartingColumnCollar)
    (hY : C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1)
    (hZ : C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    (C.original.footprint.finsetCells ∪ C.directBase) ∪ C.remainingG =
      (C.original.footprint.finsetCells ∪ C.original.gTerminal) ∪ C.directCore := by
  rw [Finset.union_assoc, ← C.gTerminal_union_directCore hY hZ, ← Finset.union_assoc]

namespace LiteralCohortTags

/-- Fold the original owner-indexed omissions over the whole actual
band. Exact source tags produce every path once at its own native node. -/
theorem nativeOwnerOmitted_cover {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (omitted : ↥S → Finset (Site 3)) (path : Slot S level len start top → Finset (Site 3))
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar) :
    let D := ↥(startingCollarSlots S level len start top)
    let own := eventOwner S level len start top
    let mode := eventMode S level len start top
    let shape (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let terminal (p : ι) := (mode p).nativeTerminals (anchor p) (side p) (f p) (L p)
    (∀ v, mode v.val ≠ .startingParked → omitted v =
      terminal v.val ∪ (nativeNodeSlots S level len start top v).biUnion path) →
    (∀ (d : D), let v := own d.val
      omitted v = ((C d).original.footprint.finsetCells ∪ (C d).directBase ∪ (C d).remainingG) ∪ path d.val) →
    (∀ (d : D), (C d).original = shape (own d.val).val) →
    (∀ (d : D), (C d).footprintWidth 1 + (C d).collarWidth 0 ≤ (C d).carrierWidth 1) →
    (∀ (d : D), (C d).footprintWidth 2 + (C d).collarWidth 1 ≤ (C d).carrierWidth 2) →
    Finset.univ.biUnion omitted =
      (S.biUnion terminal ∪ Finset.univ.biUnion path) ∪ Finset.univ.biUnion (fun d : D => (C d).directCore) := by
  classical
  intro D own mode shape terminal hOrdinary hStarting hCar hY hZ
  let direct (v : ↥S) := (Finset.univ.filter fun d : D => own d.val = v).biUnion fun d => (C d).directCore
  have atOwner (v : ↥S) :
      omitted v = (terminal v.val ∪ (nativeNodeSlots S level len start top v).biUnion path) ∪ direct v := by
    by_cases hv : mode v.val = .startingParked
    · obtain ⟨d, hd, _⟩ := existsUnique_startingCollarSlot_of_owner S level len start top v hv
      change own d.val = v at hd
      subst v
      have hSlots : nativeNodeSlots S level len start top (own d.val) = {d.val} := by
        ext t
        rw [mem_nativeNodeSlots, Finset.mem_singleton]
        exact ⟨startingSlot_of_same_owner S level len start top d t, fun e => e ▸ rfl⟩
      have hdirect : direct (own d.val) = (C d).directCore := by
        have hD : Finset.univ.filter (fun t : D => own t.val = own d.val) = {d} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Subtype.ext (startingSlot_of_same_owner S level len start top d t.val h),
            fun e => e ▸ rfl⟩
        simp [direct, hD]
      have hTerm : terminal (own d.val).val = (C d).original.footprint.finsetCells ∪ (C d).original.gTerminal := by
        rw [hCar d]
        simp [terminal, hv, OpenCornerExteriorMode.nativeTerminals, shape]
      rw [hStarting d, hSlots, Finset.singleton_biUnion, hdirect, hTerm,
        (C d).terminal_and_directCore_eq (hY d) (hZ d)]
      ac_rfl
    · have hdirect : direct v = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨d, hd, _⟩ := Finset.mem_biUnion.mp hx
        have hEq := (Finset.mem_filter.mp hd).2
        apply hv
        rw [← hEq]
        exact ((mem_startingCollarSlots S level len start top).mp d.property).2
      simp [hOrdinary v hv, hdirect]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, atOwner]
  constructor
  · rintro ⟨v, (hx | hx) | hx⟩
    · exact Or.inl (Or.inl ⟨v.val, v.property, hx⟩)
    · obtain ⟨t, _, ht⟩ := hx
      exact Or.inl (Or.inr ⟨t, ht⟩)
    · obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hx
      exact Or.inr ⟨d, hd⟩
  · rintro ((⟨p, hp, hx⟩ | ⟨t, ht⟩) | ⟨d, hd⟩)
    · exact ⟨⟨p, hp⟩, Or.inl (Or.inl hx)⟩
    · exact ⟨own t, Or.inl (Or.inr ⟨t, (mem_nativeNodeSlots S level len start top).mpr rfl, ht⟩)⟩
    · exact ⟨own d.val, Or.inr (Finset.mem_biUnion.mpr
        ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hd⟩)⟩

end LiteralCohortTags

end ContinuousRectangleTilings

end

/-! Original terminal charges use the entire unchanged physical input before any starting split. -/
set_option autoImplicit false
set_option maxHeartbeats 3450000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

theorem actualEvent_rawCore_disjoint {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (R : ↥S → HalfOpenLatticeBox 3)
    (path : Slot S level len start top → Finset (Site 3))
    (late : Cut S level len start top → Finset (Site 3)) :
    let own := eventOwner S level len start top
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let terminals (v : ↥S) := (eventMode S level len start top v.val).nativeTerminals
      (anchor v.val) (side v.val) (f v.val) (L v.val)
    let raw := slotRawInput S level len start top F carrier
    (∀ p ∈ S, ∀ j, f p j ≤ L p j) →
    (∀ v, terminals v ⊆ (R v).finsetCells) →
    (∀ t, path t ⊆ (R (own t)).finsetCells ∧ Disjoint (terminals (own t)) (path t)) →
    (Pairwise fun v w => (R v).SeparatedBy (R w) 1) →
    (∀ z v, Disjoint (late z) (R v).finsetCells) →
    ∀ z : Cut S level len start top,
      Disjoint ((groups S level len start top z).biUnion raw)
        ((Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪ late z) := by
  classical
  intro own A F carrier terminals raw hSize hTerminal hPath hSep hLate z
  have hRaw (t : Slot S level len start top) : raw t ⊆ terminals (own t) :=
    slotRawInput_subset_nativeTerminals S level len start top F carrier anchor side f L
      (fun _ => rfl) (fun _ => rfl) hSize t
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hy
    by_cases he : own t = own u.val
    · exact Finset.disjoint_left.mp (hPath u.val).2 (he ▸ hRaw t ht) hu
    · exact Finset.disjoint_left.mp ((hSep he).disjoint_finsetCells (by norm_num))
        (hTerminal (own t) (hRaw t ht)) ((hPath u.val).1 hu)
  · exact Finset.disjoint_left.mp (hLate z (own t)) hy (hTerminal _ (hRaw t ht))

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Exact event arena geometry from actual selected receiver ownership and placed late routes. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

private theorem slot_biUnion_of_subtype {ι : Type} (I : Finset ι) (region : ι → Finset (Site 3)) :
    (Finset.univ.biUnion fun t : ↥I => region t.val) = I.biUnion region := by
  classical
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.property, ht⟩, fun ⟨t, ht, hx⟩ => ⟨⟨t, ht⟩, hx⟩⟩

/-- The caller supplies the physical pieces selected by the native and
regular placement lemmas. Their exact disjoint assembly and omission ledger
are derived together in the form used by the positive compiler. -/
theorem selectedEventBody_geometry_p2mProof_6d0071c64d8a {ι : Type} [DecidableEq ι]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start : ℤ) (height : ℕ)
    (B : HalfOpenLatticeBox 3) (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (R : ↥S → HalfOpenLatticeBox 3) (omitted : ↥S → Finset (Site 3)) (stationary : Finset (Site 3))
    (guard clear : ℤ) :
    let top := start + (height : ℤ)
    let own := eventOwner S level len start top
    let D := ↥(startingCollarSlots S level len start top)
    let T := Cut S level len start top
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let mode := eventMode S level len start top
    let terminal (v : ↥S) := (mode v.val).nativeTerminals (anchor v.val) (side v.val) (f v.val) (L v.val)
    let slots (v : ↥S) := ↥(nativeNodeSlots S level len start top v)
    ∀ (C : D → StartingColumnCollar) (path : Slot S level len start top → Finset (Site 3))
      (late : T → Finset (Site 3)),
    let direct (d : D) := (C d).directBase
    let raw := slotRawInput S level len start top F carrier
    let trimmed := slotTrimmedInput S level len start top F carrier C
    let input (z : T) := (groups S level len start top z).biUnion trimmed
    let core (z : T) := (Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪ late z
    let arena (z : T) := input z ∪ core z
    let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
    let occupied (d : D) := (C d).original.footprint.finsetCells ∪ direct d ∪ (C d).remainingG
    (∀ p ∈ S, ∀ j, f p j ≤ L p j) →
    (∀ d : D, C d = ⟨anchor (own d.val).val, side (own d.val).val, f (own d.val).val, L (own d.val).val,
      (C d).collarWidth, (C d).extensionWidth⟩) →
    (∀ d : D, (C d).footprintWidth 1 + (C d).collarWidth 0 ≤ (C d).carrierWidth 1) →
    (∀ d : D, (C d).footprintWidth 2 + (C d).collarWidth 1 ≤ (C d).carrierWidth 2) →
    (∀ v, mode v.val ≠ .startingParked → omitted v = terminal v ∪ (nativeNodeSlots S level len start top v).biUnion path) →
    (∀ d : D, omitted (own d.val) = occupied d ∪ path d.val) →
    (∀ v, mode v.val ≠ .startingParked →
      (∀ t : slots v, path t.val ⊆ (R v).finsetCells ∧ Disjoint (terminal v) (path t.val)) ∧
      (Pairwise fun t u : slots v => Disjoint (path t.val) (path u.val)) ∧ terminal v ⊆ (R v).finsetCells) →
    (∀ d : D, omitted (own d.val) ⊆ (R (own d.val)).finsetCells ∧ Disjoint (occupied d) (path d.val)) →
    (∀ v, (R v).IsNestedIn B) →
    (Pairwise fun v w => (R v).SeparatedBy (R w) 1) →
    (∀ v, Disjoint (R v).finsetCells stationary) →
    (∀ z, late z ⊆ B.finsetCells \ stationary) →
    (∀ z v, Disjoint (late z) (R v).finsetCells) →
    (Pairwise fun z w => Disjoint (late z) (late w)) →
    (∀ d : D, ∀ Q : HalfOpenLatticeBox 3, Q.finsetCells ⊆ direct d →
      (∀ j, Q.lower j < Q.upper j) →
      (if (C d).reflected 0 then Q.upper 0 + clear ≤ (C d).original.footprint.lower 0
        else (C d).original.footprint.upper 0 + clear ≤ Q.lower 0) →
      (Q.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆ (R (own d.val)).finsetCells ∧
      Disjoint ((C d).remainingG ∪ path d.val) (Q.guardNeighborhood guard).finsetCells) →
    (∀ d, (C d).original.gTerminal = raw d.val) ∧
    (∀ z : T, Disjoint (input z) (core z)) ∧
    (∀ x : T ⊕ D, Sum.elim arena direct x ⊆ B.finsetCells \ parked) ∧
    (Pairwise fun x y : T ⊕ D => Disjoint (Sum.elim arena direct x) (Sum.elim arena direct y)) ∧
    Finset.univ.biUnion omitted =
      ((S.biUnion fun p => (mode p).nativeTerminals (anchor p) (side p) (f p) (L p)) ∪ Finset.univ.biUnion path) ∪
        Finset.univ.biUnion (fun d => (C d).directCore) ∧
    (∀ v, omitted v ⊆ (R v).finsetCells) ∧
    (∀ t, Disjoint (trimmed t) (path t)) ∧
    (Pairwise fun t u => Disjoint (trimmed t ∪ path t) (trimmed u ∪ path u)) ∧
    (∀ t, trimmed t ∪ path t ⊆ (R (own t)).finsetCells) ∧
    (∀ z, Disjoint ((groups S level len start top z).biUnion raw) (core z)) ∧
    ∀ d (Q : HalfOpenLatticeBox 3), Q.finsetCells ⊆ direct d →
      (∀ j, Q.lower j < Q.upper j) →
      (if (C d).reflected 0 then Q.upper 0 + clear ≤ (C d).original.footprint.lower 0
        else (C d).original.footprint.upper 0 + clear ≤ Q.lower 0) →
      (∀ z, Disjoint (arena z) (Q.guardNeighborhood guard).finsetCells) ∧
        (∀ e ≠ d, Disjoint (direct e) (Q.guardNeighborhood guard).finsetCells) := by
  classical
  intro top own D T A F carrier mode terminal slots C path late direct raw trimmed input core arena parked occupied
    hSize hC hY hZ hOrd hStarting hOrdFit hStartFit hR hSep hRStat hLate hLateOwner hLatePair hGuardLocal
  have hShape (d : D) : (C d).original = A (own d.val).val := by
    exact congrArg StartingColumnCollar.original (hC d)
  have hRead (d : D) : (C d).original.gTerminal = raw d.val := by
    have h := startingSlot_originalG_eq_slotRawInput S level len start top anchor side f L
      (fun t => (C t).collarWidth) (fun t => (C t).extensionWidth) hSize d
    change (A (own d.val).val).gTerminal = raw d.val at h
    simpa only [hShape d] using h
  obtain ⟨hOmitFit, hTerminal, hPaths, hPathsLocal, hDirect⟩ :=
    selectedReceiverNativeGeometry S level len start top anchor side f L R omitted path C
      hOrd hStarting hShape hY hZ hOrdFit hStartFit
  obtain ⟨hSlot, _, hPark, hLocal, hInj, hDirectSlot, hSlotPark, hDirectPark, hInPath, hParkEq⟩ :=
    actualEventNativePieces_geometry S level len start height anchor side f L R hSize C path
      hRead (fun d => congrArg (fun A : OpenCornerArenas => A.footprint.finsetCells) (hShape d))
      hY hZ hTerminal hPaths hPathsLocal hDirect
  let parkedAt (v : ↥S) := if v.val ∈ parkedBandPorts S start height level len then F v.val else ∅
  have hParked : Finset.univ.biUnion parkedAt ∪ stationary = parked :=
    congrArg (fun U => U ∪ stationary) hParkEq
  obtain ⟨hApart, hInside, hPair⟩ :=
    actualEventArena_geometry S level len start top B R trimmed path late direct (fun d => own d.val) parkedAt stationary
      hSep hR hSlot (fun d => (hDirect d).1) hPark hRStat hLocal hInj hDirectSlot hSlotPark hDirectPark hInPath
      hLate hLateOwner hLatePair
  have hCore (z : T) : core z = (groups S level len start top z).biUnion path ∪ late z := by
    unfold core
    exact congrArg (fun U => U ∪ late z) (slot_biUnion_of_subtype (groups S level len start top z) path)
  have hArena (z : T) : arena z = input z ∪ ((groups S level len start top z).biUnion path ∪ late z) :=
    congrArg (input z ∪ ·) (hCore z)
  refine ⟨hRead, ?_, ?_, ?_, nativeOwnerOmitted_cover S level len start top anchor side f L omitted path C
    hOrd hStarting hShape hY hZ, hOmitFit, hInPath, ?_, hSlot, ?_, ?_⟩
  · intro z
    rw [hCore]
    exact hApart z
  · rintro (z | d)
    · rw [Sum.elim_inl, hArena z]
      simpa only [Sum.elim_inl, hParked] using hInside (.inl z)
    · simpa only [Sum.elim_inr, hParked] using hInside (.inr d)
  · have hEq (x : T ⊕ D) :
        Sum.elim arena direct x =
          Sum.elim (fun z => input z ∪ ((groups S level len start top z).biUnion path ∪ late z)) direct x := by
      cases x with
      | inl z => exact hArena z
      | inr d => rfl
    intro a b hab
    rw [hEq a, hEq b]
    exact hPair hab
  · intro t u hne
    by_cases he : own t = own u
    · exact hLocal t u hne he
    · exact ((hSep he).disjoint_finsetCells (by norm_num)).mono (hSlot t) (hSlot u)
  · exact actualEvent_rawCore_disjoint S level len start top anchor side f L R path late hSize
      hTerminal hPaths hSep hLateOwner
  · exact startingGuard_avoids_actualCohortArenas S level len start top B R guard clear F carrier C path late
      (fun v => (hR v).finsetCells_subset) (fun _ _ h => (hSep h).disjoint_finsetCells (by norm_num)) hSlot
      (fun d => (hDirect d).1) hLateOwner (fun z => (hLate z).trans Finset.sdiff_subset) hGuardLocal

end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.selectedEventBody_geometry_p2mProof_6d0071c64d8a := @ContinuousRectangleTilings.LiteralCohortTags.selectedEventBody_geometry_p2mProof_6d0071c64d8a
