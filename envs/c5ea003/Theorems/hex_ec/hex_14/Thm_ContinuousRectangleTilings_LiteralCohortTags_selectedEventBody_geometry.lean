-- Prove2me | Theorems.hex_ec.hex_14.Thm_ContinuousRectangleTilings_LiteralCohortTags_selectedEventBody_geometry
-- name    : ContinuousRectangleTilings.LiteralCohortTags.selectedEventBody_geometry
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:03:46.602497+00:00
-- url     : https://prove2.me/theorems/ec14ffe9-9152-5604-83bf-3bbadb50f4bf
-- title:
--   Exact body and omission geometry for a selected event
-- statement:
--   The selected native paths, starting collars and late regular regions determine pairwise disjoint cohort and direct arenas in the true event exterior. The exact omission union consists of native terminals, literal paths and the direct cores of the starting collars, and the stated direct guards miss the other pieces.
-- source:
--   Lean project Theorems/RectangleTilingsSelectedEventBodyGeometry.lean, lines 19–143. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_82.hex_bf.Def_RectangleTilingsJointNativeOwnerReceivers
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_de.hex_61.Def_RectangleTilingsActualStartingSlots
import Definitions.hex_3a.hex_fa.Def_RectangleTilingsStartingDirectGuardEnclosure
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
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Exact event arena geometry from actual selected receiver ownership and placed late routes. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

section
namespace ContinuousRectangleTilings.LiteralCohortTags
end ContinuousRectangleTilings.LiteralCohortTags
open ContinuousRectangleTilings
open ContinuousRectangleTilings.LiteralCohortTags

theorem ContinuousRectangleTilings.LiteralCohortTags.selectedEventBody_geometry {ι : Type} [DecidableEq ι]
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
        (∀ e ≠ d, Disjoint (direct e) (Q.guardNeighborhood guard).finsetCells) := by sorry
