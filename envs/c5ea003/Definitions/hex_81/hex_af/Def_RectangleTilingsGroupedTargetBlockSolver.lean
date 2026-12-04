-- Prove2me | Definitions.hex_81.hex_af.Def_RectangleTilingsGroupedTargetBlockSolver
-- name    : RectangleTilingsGroupedTargetBlockSolver
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:55:38.680713+00:00
-- url     : https://prove2.me/theorems/81af6d01-f91d-5687-998d-48bfad775916
-- title:
--   RectangleTilingsGroupedTargetBlockSolver

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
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
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_d2.hex_fc.Def_RectangleTilingsGroupedBoundaryRoomPlacement
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A quantitative positive solver for literal projected phase blocks.
The input data are geometric catalogues and exact physical unions. No
positive block filler or native room layout is an input. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

structure BoundaryGroupedBlockData
    (minimum nativeCount carrierCount oldCount oldBound oldClear C mesh frameBound : ℕ)
    (B : HalfOpenLatticeBox 3) (stationary ports : Finset (Site 3)) where
  nativeN : ℕ
  carrierN : ℕ
  W : Fin nativeN → HalfOpenLatticeBox 3
  J : Finset (Fin carrierN)
  foreign : Fin carrierN → HalfOpenLatticeBox 3
  F : ↥J → HalfOpenLatticeBox 2
  upper : ↥J → Bool
  oldN : ↥J → ℕ
  old : ∀ r, Fin (oldN r) → HalfOpenLatticeBox 3
  native_count : nativeN ≤ nativeCount
  carrier_count : carrierN ≤ carrierCount
  lateral : ∀ j : Fin 2, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ
  movie : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0
  regular : ∀ v, HasRegularEndpoints B C (W v)
  connected : RegionPathConnected LatticeUnitAdjacent
    (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3)))
  nonempty : (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty
  foreign_nested : ∀ r ∈ Finset.univ \ J, (foreign r).IsNestedIn B
  foreign_inner : ∀ r ∈ Finset.univ \ J, ∀ j, (C : ℤ) ≤ (foreign r).upper j - (foreign r).lower j
  foreign_nonspanning : ∀ r ∈ Finset.univ \ J, NonspanningTwo B (foreign r)
  foreign_lower : ∀ r ∈ Finset.univ \ J, ∀ j,
    (foreign r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (foreign r).lower j - B.lower j
  foreign_upper : ∀ r ∈ Finset.univ \ J, ∀ j,
    (foreign r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (foreign r).upper j
  foreign_pair : (((Finset.univ \ J : Finset (Fin carrierN)) : Set (Fin carrierN)).Pairwise
    fun r s => (foreign r).SeparatedBy (foreign s) (6 * (C : ℤ) + 1))
  foreign_avoid : ∀ r ∈ Finset.univ \ J, ∀ v, (foreign r).SeparatedBy (W v) (3 * (C : ℤ) + 1)
  frame_nested : ∀ r, (F r).IsNestedIn (tailLatticeBox B)
  frame_width : ∀ r j, (F r).upper j - (F r).lower j ≤ (frameBound : ℤ)
  frame_pair : Pairwise fun r s => upper r = upper s →
    (F r).SeparatedBy (F s) (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1)
  frame_foreign : ∀ s r, r ∈ Finset.univ \ J →
    (F s).SeparatedBy (tailLatticeBox (foreign r)) (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1)
  frame_network : ∀ s v,
    (F s).SeparatedBy (tailLatticeBox (W v)) (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1)
  old_count : ∀ r, oldN r ≤ oldCount
  old_nested : ∀ r j, (old r j).IsNestedIn B
  old_face : ∀ r j, if upper r then (old r j).upper 0 = B.upper 0 else (old r j).lower 0 = B.lower 0
  old_width : ∀ r j k, (minimum : ℤ) ≤ (old r j).upper k - (old r j).lower k ∧
    (old r j).upper k - (old r j).lower k ≤ (oldBound : ℤ)
  old_lateral : ∀ r j k, (oldClear : ℤ) ≤ (old r j).lower k.succ - (F r).lower k ∧
    (oldClear : ℤ) ≤ (F r).upper k - (old r j).upper k.succ
  old_pair : ∀ r, Pairwise fun j k => (old r j).SeparatedBy (old r k) (oldClear : ℤ)
  stationary_literal : stationary = (Finset.univ.biUnion fun v => (W v).finsetCells) ∪
    (Finset.univ \ J).biUnion fun r => (foreign r).finsetCells
  ports_literal : ports = Finset.univ.biUnion fun r => Finset.univ.biUnion fun j => (old r j).finsetCells



end ContinuousRectangleTilings


