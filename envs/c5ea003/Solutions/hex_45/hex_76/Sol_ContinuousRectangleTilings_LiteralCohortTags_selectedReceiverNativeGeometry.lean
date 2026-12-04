-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.selectedReceiverNativeGeometry
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:45:30.034218+00:00
-- url     : https://prove2.me/submissions/e4cbaddd-6c5b-40d9-aa38-f4fb02fcb0b0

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
import Definitions.hex_de.hex_61.Def_RectangleTilingsActualStartingSlots
import Definitions.hex_3a.hex_fa.Def_RectangleTilingsStartingDirectGuardEnclosure
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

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



end LiteralCohortTags

end ContinuousRectangleTilings

end

/-! Flatten the actual ordinary and starting receiver certificates over the original event tags. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

theorem selectedReceiverNativeGeometry_p2mProof_344a808115f5 {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (R : ↥S → HalfOpenLatticeBox 3) (omitted : ↥S → Finset (Site 3))
    (path : Slot S level len start top → Finset (Site 3))
    (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar) :
    let D := ↥(startingCollarSlots S level len start top)
    let own := eventOwner S level len start top
    let mode := eventMode S level len start top
    let slots (v : ↥S) := ↥(nativeNodeSlots S level len start top v)
    let terminal (v : ↥S) := (mode v.val).nativeTerminals (anchor v.val) (side v.val) (f v.val) (L v.val)
    let occupied (d : D) := (C d).original.footprint.finsetCells ∪ (C d).directBase ∪ (C d).remainingG
    (∀ v, mode v.val ≠ .startingParked → omitted v = terminal v ∪ (nativeNodeSlots S level len start top v).biUnion path) →
    (∀ d : D, omitted (own d.val) = occupied d ∪ path d.val) →
    (∀ d : D, (C d).original = openCornerArenas (anchor (own d.val).val) (side (own d.val).val) (f (own d.val).val) (L (own d.val).val)) →
    (∀ d : D, (C d).footprintWidth 1 + (C d).collarWidth 0 ≤ (C d).carrierWidth 1) →
    (∀ d : D, (C d).footprintWidth 2 + (C d).collarWidth 1 ≤ (C d).carrierWidth 2) →
    (∀ v, mode v.val ≠ .startingParked →
      (∀ t : slots v, path t.val ⊆ (R v).finsetCells ∧ Disjoint (terminal v) (path t.val)) ∧
      (Pairwise fun t u : slots v => Disjoint (path t.val) (path u.val)) ∧ terminal v ⊆ (R v).finsetCells) →
    (∀ d : D, omitted (own d.val) ⊆ (R (own d.val)).finsetCells ∧ Disjoint (occupied d) (path d.val)) →
    (∀ v, omitted v ⊆ (R v).finsetCells) ∧
    (∀ v, terminal v ⊆ (R v).finsetCells) ∧
    (∀ t, path t ⊆ (R (own t)).finsetCells ∧ Disjoint (terminal (own t)) (path t)) ∧
    (∀ t u, t ≠ u → own t = own u → Disjoint (path t) (path u)) ∧
    ∀ d : D, (C d).directBase ⊆ (R (own d.val)).finsetCells ∧ Disjoint (C d).directBase (path d.val) := by
  classical
  intro D own mode slots terminal occupied hOrd hStart hC hY hZ hOrdFit hStartFit
  have hOcc (d : D) : occupied d ⊆ (R (own d.val)).finsetCells ∧
      path d.val ⊆ (R (own d.val)).finsetCells := by
    have h := (hStartFit d).1
    rw [hStart d] at h
    exact ⟨Finset.subset_union_left.trans h, Finset.subset_union_right.trans h⟩
  have hStartTerm (d : D) : terminal (own d.val) ⊆ occupied d := by
    have hm := ((mem_startingCollarSlots S level len start top).mp d.property).2
    have hEq : terminal (own d.val) = (C d).original.footprint.finsetCells ∪ (C d).original.gTerminal := by
      change (mode (own d.val).val).nativeTerminals _ _ _ _ = _
      change mode (own d.val).val = .startingParked at hm
      rw [hm, hC d]
      rfl
    unfold occupied
    rw [hEq, (C d).terminal_and_directCore_eq (hY d) (hZ d)]
    exact Finset.subset_union_left
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hm : mode v.val = .startingParked
    · obtain ⟨d, he, _⟩ := existsUnique_startingCollarSlot_of_owner S level len start top v hm
      change own d.val = v at he
      rw [← he]
      exact (hStartFit d).1
    · obtain ⟨ht, _, hterm⟩ := hOrdFit v hm
      rw [hOrd v hm]
      refine Finset.union_subset hterm (Finset.biUnion_subset.mpr ?_)
      intro t h
      exact (ht ⟨t, h⟩).1
  · intro v
    by_cases hm : mode v.val = .startingParked
    · obtain ⟨d, he, _⟩ := existsUnique_startingCollarSlot_of_owner S level len start top v hm
      change own d.val = v at he
      rw [← he]
      exact (hStartTerm d).trans (hOcc d).1
    · exact (hOrdFit v hm).2.2
  · intro t
    by_cases hm : mode (own t).val = .startingParked
    · obtain ⟨d, he, _⟩ := existsUnique_startingCollarSlot_of_owner S level len start top (own t) hm
      have h := eq_startingSlot_of_sameOwner S level len start top d t he.symm
      subst t
      exact ⟨(hOcc d).2, (hStartFit d).2.mono_left (hStartTerm d)⟩
    · exact (hOrdFit (own t) hm).1 ⟨t, (mem_nativeNodeSlots S level len start top).mpr rfl⟩
  · intro t u htu he
    by_cases hm : mode (own t).val = .startingParked
    · obtain ⟨d, hd, _⟩ := existsUnique_startingCollarSlot_of_owner S level len start top (own t) hm
      exact (htu ((eq_startingSlot_of_sameOwner S level len start top d t hd.symm).trans
        (eq_startingSlot_of_sameOwner S level len start top d u (he.symm.trans hd.symm)).symm)).elim
    · let x : slots (own t) := ⟨t, (mem_nativeNodeSlots S level len start top).mpr rfl⟩
      let y : slots (own t) := ⟨u, (mem_nativeNodeSlots S level len start top).mpr he.symm⟩
      exact (hOrdFit (own t) hm).2.1 (show x ≠ y from fun h => htu (congrArg Subtype.val h))
  · intro d
    have h : (C d).directBase ⊆ occupied d :=
      Finset.subset_union_right.trans Finset.subset_union_left
    exact ⟨h.trans (hOcc d).1, (hStartFit d).2.mono_left h⟩

end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.selectedReceiverNativeGeometry_p2mProof_344a808115f5 := @ContinuousRectangleTilings.LiteralCohortTags.selectedReceiverNativeGeometry_p2mProof_344a808115f5
