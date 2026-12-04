-- Prove2me | Theorems.hex_fc.hex_ed.Thm_ContinuousRectangleTilings_ProtectedNetworkLayout_nativeLead_commonContacts
-- name    : ContinuousRectangleTilings.ProtectedNetworkLayout.nativeLead_commonContacts
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:17:06.109547+00:00
-- url     : https://prove2.me/theorems/fcedf2e7-9b70-568a-8a0f-f5f9615c599d
-- title:
--   Exact network contacts for native delivery tubes
-- statement:
--   For a protected network with actual native owners and assigned grid rooms, the theorem gives the required endpoint attachments for both the regular network corridors and native leads. Every room-end contact lies in the transverse span of its core. The selected native receiving corners avoid all corridor ends.
-- source:
--   Lean project Theorems/RectangleTilingsNativeLeadCommonContacts.lean, lines 21–109. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Register actual regular and native lead tubes in the same projected exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 15000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.ProtectedNetworkLayout.nativeLead_commonContacts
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
      StraightCorridorShell.endSites (outer i) (core i) (axis i)) := by sorry
