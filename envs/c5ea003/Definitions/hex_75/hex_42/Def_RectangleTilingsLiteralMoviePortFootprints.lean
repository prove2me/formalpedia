-- Prove2me | Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
-- name    : RectangleTilingsLiteralMoviePortFootprints
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:40:03.359124+00:00
-- url     : https://prove2.me/theorems/7542ea94-6411-542a-8c0e-0a8f82569607
-- title:
--   RectangleTilingsLiteralMoviePortFootprints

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
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting

/-! Literal footprints of all outlets sharing a movie face. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}

def footprint (S : LiteralMoviePorts M movie face upper bound forward U) (j : Fin S.count) :
    HalfOpenLatticeBox 3 := projectedLatticeBox (S.box j) movie

def nearMovieLevel (face : ℤ) (forward : Bool) : ℤ := if forward then face - 1 else face

/-- Every projected footprint has its full literal slice on the inward
face. This fixes the carrier before it is extended or transported. -/
theorem footprint_mem_iff (S : LiteralMoviePorts M movie face upper bound forward U)
    (j : Fin S.count) (v : Site 3) :
    v ∈ (S.footprint j).finsetCells ↔
      (movie.insertNth (nearMovieLevel face forward) v : Site 4) ∈ (S.box j).finsetCells := by
  have hNE : movie ≠ S.normal j := (S.normal_ne j).symm
  have hWidth := (S.transverse j movie hNE).1
  have hAt := S.on_face j
  constructor
  · intro hv
    apply ((S.box j).mem_finsetCells_iff _).mpr
    intro k
    by_cases h : k = movie
    · subst k
      simp only [Fin.insertNth_apply_same]
      cases forward
      · simp only [Bool.false_eq_true, if_false, nearMovieLevel] at hAt ⊢
        omega
      · simp only [if_true, nearMovieLevel] at hAt ⊢
        omega
    · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq h
      simpa only [Fin.insertNth_apply_succAbove] using ((S.footprint j).mem_finsetCells_iff _).mp hv p
  · intro hv
    apply ((S.footprint j).mem_finsetCells_iff _).mpr
    intro k
    simpa only [Fin.insertNth_apply_succAbove] using ((S.box j).mem_finsetCells_iff _).mp hv (movie.succAbove k)





end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts


