-- Prove2me | Theorems.hex_b4.hex_e5.Thm_ContinuousRectangleTilings_LiteralCohortTags_actualEventArena_geometry
-- name    : ContinuousRectangleTilings.LiteralCohortTags.actualEventArena_geometry
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:41:59.579487+00:00
-- url     : https://prove2.me/theorems/b4e5a302-106e-5f6f-9e90-700fcc1e72a2
-- title:
--   Disjoint literal arenas and direct collars for an ordinary event
-- statement:
--   For a fixed ordinary-event slot table, assume each input and path and each direct collar lies in its actual owning guard box, with the listed local disjointness. The theorem shows that every assembled arena and direct collar is in the available projected base and that these pieces are pairwise disjoint. Within a cohort its inputs avoid its entire core.
-- source:
--   Lean project Theorems/RectangleTilingsActualEventArenaGeometry.lean, lines 29–150. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and exact local geometry (lines 194–204).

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
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Exact disjointness and ambient containment of the completed event arenas. -/
set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

section
namespace ContinuousRectangleTilings.LiteralCohortTags
end ContinuousRectangleTilings.LiteralCohortTags
open ContinuousRectangleTilings
open ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.LiteralCohortTags.actualEventArena_geometry {ι U : Type} [Fintype U]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (R : ↥S → HalfOpenLatticeBox 3)
    (input path : Slot S level len start top → Finset (Site 3))
    (late : Cut S level len start top → Finset (Site 3))
    (direct : U → Finset (Site 3)) (directOwner : U → ↥S)
    (parked : ↥S → Finset (Site 3)) (stationary : Finset (Site 3))
    (hOwnerApart : Pairwise fun v w => (R v).SeparatedBy (R w) 1)
    (hR : ∀ v, (R v).IsNestedIn B)
    (hSlot : ∀ t, input t ∪ path t ⊆ (R (eventOwner S level len start top t)).finsetCells)
    (hDirect : ∀ u, direct u ⊆ (R (directOwner u)).finsetCells)
    (hPark : ∀ v, parked v ⊆ (R v).finsetCells)
    (hRStat : ∀ v, Disjoint (R v).finsetCells stationary)
    (hSlotLocal : ∀ t u, t ≠ u → eventOwner S level len start top t = eventOwner S level len start top u →
      Disjoint (input t ∪ path t) (input u ∪ path u))
    (hDirectOwner : Function.Injective directOwner)
    (hDirectSlot : ∀ u t, directOwner u = eventOwner S level len start top t →
      Disjoint (direct u) (input t ∪ path t))
    (hSlotPark : ∀ t, Disjoint (input t ∪ path t) (parked (eventOwner S level len start top t)))
    (hDirectPark : ∀ u, Disjoint (direct u) (parked (directOwner u)))
    (hInputPath : ∀ t, Disjoint (input t) (path t))
    (hLate : ∀ z, late z ⊆ B.finsetCells \ stationary)
    (hLateOwner : ∀ z v, Disjoint (late z) (R v).finsetCells)
    (hLateApart : Pairwise fun z w => Disjoint (late z) (late w)) :
    let core (z : Cut S level len start top) := ((groups S level len start top z).biUnion path) ∪ late z
    let arena (z : Cut S level len start top) := ((groups S level len start top z).biUnion input) ∪ core z
    let pieces : Cut S level len start top ⊕ U → Finset (Site 3) := Sum.elim arena direct
    let available := B.finsetCells \ ((Finset.univ.biUnion parked) ∪ stationary)
    (∀ z, Disjoint ((groups S level len start top z).biUnion input) (core z)) ∧
      (∀ t, pieces t ⊆ available) ∧ Pairwise (fun a b => Disjoint (pieces a) (pieces b)) := by sorry
