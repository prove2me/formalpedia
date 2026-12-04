-- Prove2me | Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
-- name    : RectangleTilingsActualGroupedBlockData
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:56:44.124996+00:00
-- url     : https://prove2.me/theorems/8ff5407a-76f5-57c3-be9e-4c7013a08560
-- title:
--   RectangleTilingsActualGroupedBlockData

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_5f.hex_bd.Def_RectangleTilingsPhaseGroupedActiveSources
import Definitions.hex_81.hex_af.Def_RectangleTilingsGroupedTargetBlockSolver
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Canonical target-block catalogues from actual finite geometric keys.
All indices and the designated carrier mask are constructed here. Every
old packet is enumerated from its original member filter, unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

structure ActualBoundaryGroupedGeometry {ν ε σ τ : Type}
    (minimum oldCount oldBound oldClear C mesh frameBound : ℕ)
    (B : HalfOpenLatticeBox 3) (N : Finset ν) (E : Finset ε) (G : Finset σ)
    (W : ν → HalfOpenLatticeBox 3) (foreign : ε → HalfOpenLatticeBox 3)
    (members : σ → Finset τ) (old : τ → HalfOpenLatticeBox 3)
    (frame : σ → HalfOpenLatticeBox 2) (upper : σ → Bool) : Prop where
  lateral : ∀ j : Fin 2, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ
  movie : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0
  regular : ∀ v ∈ N, HasRegularEndpoints B C (W v)
  connected : RegionPathConnected LatticeUnitAdjacent
    (B.cells \ ((N.biUnion fun v => (W v).finsetCells) : Set (Site 3)))
  nonempty : (B.finsetCells \ N.biUnion (fun v => (W v).finsetCells)).Nonempty
  foreign_nested : ∀ r ∈ E, (foreign r).IsNestedIn B
  foreign_inner : ∀ r ∈ E, ∀ j, (C : ℤ) ≤ (foreign r).upper j - (foreign r).lower j
  foreign_nonspanning : ∀ r ∈ E, NonspanningTwo B (foreign r)
  foreign_lower : ∀ r ∈ E, ∀ j,
    (foreign r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (foreign r).lower j - B.lower j
  foreign_upper : ∀ r ∈ E, ∀ j,
    (foreign r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (foreign r).upper j
  foreign_pair : (E : Set ε).Pairwise fun r s =>
    (foreign r).SeparatedBy (foreign s) (6 * (C : ℤ) + 1)
  foreign_avoid : ∀ r ∈ E, ∀ v ∈ N, (foreign r).SeparatedBy (W v) (3 * (C : ℤ) + 1)
  frame_nested : ∀ r ∈ G, (frame r).IsNestedIn (tailLatticeBox B)
  frame_width : ∀ r ∈ G, ∀ j, (frame r).upper j - (frame r).lower j ≤ (frameBound : ℤ)
  frame_pair : (G : Set σ).Pairwise fun r s => upper r = upper s →
    (frame r).SeparatedBy (frame s) (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1)
  frame_foreign : ∀ s ∈ G, ∀ r ∈ E,
    (frame s).SeparatedBy (tailLatticeBox (foreign r)) (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1)
  frame_network : ∀ s ∈ G, ∀ v ∈ N,
    (frame s).SeparatedBy (tailLatticeBox (W v)) (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1)
  old_count : ∀ r ∈ G, (members r).card ≤ oldCount
  old_nested : ∀ r ∈ G, ∀ p ∈ members r, (old p).IsNestedIn B
  old_face : ∀ r ∈ G, ∀ p ∈ members r,
    if upper r then (old p).upper 0 = B.upper 0 else (old p).lower 0 = B.lower 0
  old_width : ∀ r ∈ G, ∀ p ∈ members r, ∀ k,
    (minimum : ℤ) ≤ (old p).upper k - (old p).lower k ∧
      (old p).upper k - (old p).lower k ≤ (oldBound : ℤ)
  old_lateral : ∀ r ∈ G, ∀ p ∈ members r, ∀ k,
    (oldClear : ℤ) ≤ (old p).lower k.succ - (frame r).lower k ∧
      (oldClear : ℤ) ≤ (frame r).upper k - (old p).upper k.succ
  old_pair : ∀ r ∈ G, ((members r : Finset τ) : Set τ).Pairwise fun p q =>
    (old p).SeparatedBy (old q) (oldClear : ℤ)













end ContinuousRectangleTilings


