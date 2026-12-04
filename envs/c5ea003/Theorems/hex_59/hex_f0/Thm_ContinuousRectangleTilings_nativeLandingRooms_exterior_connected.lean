-- Prove2me | Theorems.hex_59.hex_f0.Thm_ContinuousRectangleTilings_nativeLandingRooms_exterior_connected
-- name    : ContinuousRectangleTilings.nativeLandingRooms_exterior_connected
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:57:40.04118+00:00
-- url     : https://prove2.me/theorems/59f0034a-e0b9-58d5-abce-45137329fa3a
-- title:
--   Connectivity after adding native landing rooms and delivery columns
-- statement:
--   If the original native exterior is connected, the prescribed private deliveries and interior landing rooms leave the exact remaining exterior connected. The theorem assumes separation of the landing rooms, safe delivery collars, and distinct lateral addresses for the original terminals.
-- source:
--   Lean project Theorems/RectangleTilingsNativeLandingRooms.lean, lines 162–297. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and protected routing geometry (lines 194–204).

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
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
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Widen the actual native core after its fixed-aperture departure. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton ProjectedRodExterior

theorem ContinuousRectangleTilings.nativeLandingRooms_exterior_connected {I : Type*}
    (S : Finset I) (A : HalfOpenLatticeBox 3) (T wing : ℕ) (reflected : Bool) (cut : ℤ) (p : I → Site 3)
    (old : Set (Site 3)) (hT : 0 < T)
    (hInitial : RegionPathConnected WireGridAdjacent (A.cells \ old))
    (hOldBand : ∀ x ∈ old, if reflected then cut + 1 ≤ x 2 else x 2 + 1 < cut)
    (hCut : A.lower 2 < cut ∧ cut < A.upper 2)
    (hA : ∀ j, A.lower j ≤ A.upper j)
    (hSide : ∀ t ∈ S, ∀ j ≠ (2 : Fin 3),
      A.lower j < (nativeLandingRoom A T wing (p t) reflected cut).lower j ∧
      (nativeLandingRoom A T wing (p t) reflected cut).upper j < A.upper j)
    (hPair : (S : Set I).Pairwise fun t u =>
      (nativeLandingRoom A T wing (p t) reflected cut).SeparatedBy
        (nativeLandingRoom A T wing (p u) reflected cut) 1)
    (hRoom : ∀ t ∈ S, (placedGridRoom T (p t)).IsNestedIn (nativeBeforeLanding A reflected cut))
    (hDepth : ∀ t ∈ S, (T : ℤ) ≤ (nativeDeliveryEnd (nativeBeforeLanding A reflected cut) T (p t) reflected).2 -
      (nativeDeliveryEnd (nativeBeforeLanding A reflected cut) T (p t) reflected).1)
    (hOwn : ∀ t ∈ S, (placedGridRoom T (p t)).cells ⊆ old)
    (hOldSafe : ∀ t ∈ S, Disjoint (nativeDeliveryCollar (nativeBeforeLanding A reflected cut) T (p t) reflected).cells old)
    (hPrivate : (S : Set I).Pairwise fun t u => ∃ j ≠ (2 : Fin 3), p t j ≠ p u j) :
    let before := nativeBeforeLanding A reflected cut
    RegionPathConnected WireGridAdjacent
      ((A.cells \ old) \ {x | ∃ t ∈ S, x ∈ (nativeLandingRoom A T wing (p t) reflected cut).cells ∨
        x ∈ (nativeDeliveryColumn before T (p t) reflected).cells}) := by sorry
