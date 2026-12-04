-- Prove2me | Definitions.hex_ab.hex_3e.Def_RectangleTilingsOrientedWallTurnCollar
-- name    : RectangleTilingsOrientedWallTurnCollar
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:08:12.447482+00:00
-- url     : https://prove2.me/theorems/ab3ef3bd-95f1-57d0-b86d-5b2786f710b2
-- title:
--   RectangleTilingsOrientedWallTurnCollar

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
import Definitions.hex_09.hex_eb.Def_RectangleTilingsWallTurnCollar
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Coordinate reflections preserve the actual wall-turn collar,
including both literal wall contacts and every exposed neighbor. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

def cornerFlipSite (s : Fin 2 → Bool) (u : Site 2) : Site 2 :=
  fun j => if s j then -u j - 1 else u j

def cornerFlipBox (s : Fin 2 → Bool) (B : HalfOpenLatticeBox 2) : HalfOpenLatticeBox 2 :=
  ⟨fun j => if s j then -B.upper j else B.lower j, fun j => if s j then -B.lower j else B.upper j⟩

@[simp] theorem cornerFlipSite_involutive (s : Fin 2 → Bool) (u : Site 2) :
    cornerFlipSite s (cornerFlipSite s u) = u := by
  funext j
  cases h : s j <;> simp [cornerFlipSite, h]

@[simp] theorem mem_cornerFlipBox (s : Fin 2 → Bool) (B : HalfOpenLatticeBox 2) (u : Site 2) :
    cornerFlipSite s u ∈ (cornerFlipBox s B).cells ↔ u ∈ B.cells := by
  have interval (j : Fin 2) :
      (cornerFlipBox s B).lower j ≤ cornerFlipSite s u j ∧
        cornerFlipSite s u j < (cornerFlipBox s B).upper j ↔
      B.lower j ≤ u j ∧ u j < B.upper j := by
    cases h : s j <;> simp [cornerFlipSite, cornerFlipBox, h] <;> omega
  exact ⟨fun h j => (interval j).mp (h j), fun h j => (interval j).mpr (h j)⟩







end ContinuousRectangleTilings


