-- Prove2me | Theorems.hex_45.hex_76.Thm_ContinuousRectangleTilings_LiteralCohortTags_selectedReceiverNativeGeometry
-- name    : ContinuousRectangleTilings.LiteralCohortTags.selectedReceiverNativeGeometry
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:45:09.323011+00:00
-- url     : https://prove2.me/theorems/45767692-d006-5c84-9e91-3357f5063843
-- title:
--   Native geometry for selected event receivers
-- statement:
--   Suppose the omitted cells in each receiver are given by its native terminals and paths, with the specified starting-collar data in the starting-parked case. Then each omission, terminal and path fits the selected box, paths avoid their terminal, and different paths of the same owner are disjoint. The starting direct base fits its receiver and avoids its path as well.
-- source:
--   Lean project Theorems/RectangleTilingsSelectedEventOwnerGeometry.lean, lines 11–91.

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
import Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Flatten the actual ordinary and starting receiver certificates over the original event tags. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

section
namespace ContinuousRectangleTilings.LiteralCohortTags
end ContinuousRectangleTilings.LiteralCohortTags
open ContinuousRectangleTilings
open ContinuousRectangleTilings.LiteralCohortTags

theorem ContinuousRectangleTilings.LiteralCohortTags.selectedReceiverNativeGeometry {ι : Type}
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
    ∀ d : D, (C d).directBase ⊆ (R (own d.val)).finsetCells ∧ Disjoint (C d).directBase (path d.val) := by sorry
