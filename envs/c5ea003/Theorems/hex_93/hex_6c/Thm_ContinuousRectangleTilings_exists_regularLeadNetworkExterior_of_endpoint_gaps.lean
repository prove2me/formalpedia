-- Prove2me | Theorems.hex_93.hex_6c.Thm_ContinuousRectangleTilings_exists_regularLeadNetworkExterior_of_endpoint_gaps
-- name    : ContinuousRectangleTilings.exists_regularLeadNetworkExterior_of_endpoint_gaps
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:54:02.614342+00:00
-- url     : https://prove2.me/theorems/936c63a9-ad94-55b6-ae3c-5fb60d2092a1
-- title:
--   Regular lead network exterior at its actual cuts
-- statement:
--   Construct a fat chart of the regular lead network exterior from the actual node, room and tube cuts. It excludes complete raw native nodes and tube cores and restores each regular room outside its inner core and occupied face arms. The chart retains literal readbacks for both background and room-annulus cells.
-- source:
--   Lean project Theorems/RectangleTilingsGappedRegularProjectedExterior.lean, lines 13–128. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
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
import Definitions.hex_b7.hex_a2.Def_RectangleTilingsAtlasEndpointGaps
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
import Definitions.hex_21.hex_fb.Def_RectangleTilingsPeriodicRodExterior
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Positive projected exteriors for any separated finite set of literal cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedRodExterior

theorem ContinuousRectangleTilings.exists_regularLeadNetworkExterior_of_endpoint_gaps {κ V ε : Type} [Fintype κ] [Fintype V]
    (T : Finset ε) (B : HalfOpenLatticeBox 3) (raw : κ → HalfOpenLatticeBox 3)
    (room inner : V → HalfOpenLatticeBox 3) (arms : V → Finset AnnularRoomIndex)
    (outer core : ε → HalfOpenLatticeBox 3) (axis : ε → Fin 3) (g : ε → ℤ)
    (fat : ℕ) (hp : 0 < fat) :
    let node : κ ⊕ V → HalfOpenLatticeBox 3 := Sum.elim raw room
    let I := (Finset.univ : Finset (κ ⊕ V))
    let all := (I.disjSum T).disjSum (Finset.univ : Finset V)
    let atlasBox : ((κ ⊕ V) ⊕ ε) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim (Sum.elim node core) inner
    let levels := endpointLevels all B atlasBox
    let N := 2 * all.card + 2
    EndpointGaps all B atlasBox fat →
    (∀ i, (node i).IsNestedIn B) → (∀ i j, (node i).lower j < (node i).upper j) →
    (∀ i, NonspanningTwo B (node i)) →
    (Pairwise fun i k => (node i).SeparatedBy (node k) 1) →
    (∀ e ∈ T, StraightCorridorShell (outer e) (core e) (axis e) (g e)) →
    (∀ e ∈ T, 0 < g e) →
    (∀ e ∈ T, (outer e).IsNestedIn B) →
    (∀ e ∈ T, ∀ i, Disjoint (outer e).cells (node i).cells) →
    (∀ e ∈ T, TubeEndAttachment I B node (outer e) (core e) (axis e)) →
    (∀ e ∈ T, ∀ f ∈ T, e ≠ f → Disjoint (outer e).cells (core f).cells) →
    (∀ v, AnnularRoomMargins (room v) (inner v) (fat : ℤ)) →
    (∀ v, arms v ⊆ annularRoomArms) →
    (∀ v e, e ∈ T → ∀ x ∈ (room v).cells,
      x ∈ StraightCorridorShell.endSites (outer e) (core e) (axis e) →
      ∀ j ≠ axis e, (inner v).lower j ≤ x j ∧ x j < (inner v).upper j) →
    let background := B.finsetCells \ (I.biUnion (fun i => (node i).finsetCells) ∪
      T.biUnion fun e => (core e).finsetCells)
    let reserved := (Finset.univ.biUnion fun i => (raw i).finsetCells) ∪ T.biUnion fun e => (core e).finsetCells
    let occupied (v : V) := (inner v).finsetCells ∪
      (arms v).biUnion fun a => (annularGridCell (room v) (inner v) a).finsetCells
    background.Nonempty →
    ∃ A : ExteriorFatChart fat (B.finsetCells \ (reserved ∪ Finset.univ.biUnion occupied)),
      A.count ≤ (N * N) ^ 3 + 26 * Fintype.card V ∧
      (∀ x : HalfOpenLatticeBox 3, x.IsGridCell levels → x.lower ∈ background → ∃ v, A.cell v = x) ∧
      ∀ v (c : AnnularRetainedRoom (room v) (inner v) (arms v)), ∃ w, A.cell w = c.cell := by sorry
