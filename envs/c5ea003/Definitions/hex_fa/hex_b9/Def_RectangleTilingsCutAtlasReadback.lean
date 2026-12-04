-- Prove2me | Definitions.hex_fa.hex_b9.Def_RectangleTilingsCutAtlasReadback
-- name    : RectangleTilingsCutAtlasReadback
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:40:39.071075+00:00
-- url     : https://prove2.me/theorems/fab9081a-1ba2-57af-8608-5e4d4f4a3272
-- title:
--   RectangleTilingsCutAtlasReadback

import Mathlib.Data.Finset.Max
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_58.hex_32.Def_RectangleTilingsCompressProtectedChart
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Exact region and receiving-plane readback in one auxiliary atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem stretchRegion_subset_iff (φ : Fin 3 → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (U V : Finset (Site 3)) : stretchRegion φ U ⊆ stretchRegion φ V ↔ U ⊆ V := by
  constructor
  · intro h x hx
    let p : Site 3 := fun j => φ j (x j)
    have hp : p ∈ (wireGridBlock φ x).cells := by
      intro j
      exact ⟨le_rfl, hφ j (by change x j < x j + 1; omega)⟩
    have hU : p ∈ stretchRegion φ U :=
      Finset.mem_biUnion.mpr ⟨x, hx, ((wireGridBlock φ x).mem_finsetCells_iff p).mpr hp⟩
    obtain ⟨y, hy, hp'⟩ := Finset.mem_biUnion.mp (h hU)
    by_cases he : x = y
    · exact he.symm ▸ hy
    · exact (Set.disjoint_left.mp (wireGridBlock_cells_disjoint φ hφ he) hp
        (((wireGridBlock φ y).mem_finsetCells_iff p).mp hp')).elim
  · intro h x hx
    obtain ⟨y, hy, hu⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨y, h hy, hu⟩

theorem stretchRegion_disjoint_iff (φ : Fin 3 → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (U V : Finset (Site 3)) : Disjoint (stretchRegion φ U) (stretchRegion φ V) ↔ Disjoint U V := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hy
    let p : Site 3 := fun j => φ j (x j)
    have hp : p ∈ (wireGridBlock φ x).finsetCells := by
      apply ((wireGridBlock φ x).mem_finsetCells_iff p).mpr
      intro j
      exact ⟨le_rfl, hφ j (by change x j < x j + 1; omega)⟩
    exact Finset.disjoint_left.mp h
      (Finset.mem_biUnion.mpr ⟨x, hx, hp⟩) (Finset.mem_biUnion.mpr ⟨x, hy, hp⟩)
  · exact wireGridLiftCells_disjoint φ hφ





end ContinuousRectangleTilings


