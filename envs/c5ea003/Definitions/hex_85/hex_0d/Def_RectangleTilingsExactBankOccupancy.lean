-- Prove2me | Definitions.hex_85.hex_0d.Def_RectangleTilingsExactBankOccupancy
-- name    : RectangleTilingsExactBankOccupancy
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:44:59.033256+00:00
-- url     : https://prove2.me/theorems/850d9953-60b2-5afa-b3e6-a2a8c5ba6499
-- title:
--   RectangleTilingsExactBankOccupancy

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read the actual rods by their fixed bank addresses. A later event
uses precisely the preceding addresses, plus any already attached cap. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
noncomputable section

namespace ContinuousRectangleTilings.PreselectedTransverseLanes

open scoped Classical

theorem exists_exact_bankOccupancy {ν τ : Type} [Fintype ν] {M : ℕ+} {movie : Fin 4}
    {I : Finset τ} (key : ν ↪ τ) (hKey : ∀ p, key p ∈ I) (lane : ν → PeriodicMovieClip M movie) :
    let slot := ↥(I.product (Finset.univ : Finset (Fin 3)))
    let address (p : ν) : slot := ⟨(key p, (lane p).normal), Finset.mem_product.mpr ⟨hKey p, Finset.mem_univ _⟩⟩
    ∃ X : slot → Option (PeriodicMovieClip M movie),
      (∀ p, X (address p) = some (lane p)) ∧
      (∀ s R, X s = some R → ∃ p, s = address p ∧ R = lane p) ∧
      Finset.univ.biUnion (fun s => occupiedFootprint (X s)) =
        Finset.univ.biUnion (fun p => (lane p).footprint.finsetCells) := by
  intro slot address
  have hAddr : Function.Injective address := by
    intro p q he
    exact key.injective (congrArg (fun s : slot => s.val.1) he)
  let owner (s : slot) := ∃ p, address p = s
  let X (s : slot) : Option (PeriodicMovieClip M movie) :=
    if h : owner s then some (lane h.choose) else none
  have hRead (p : ν) : X (address p) = some (lane p) := by
    have h : owner (address p) := ⟨p, rfl⟩
    change (if h : owner (address p) then some (lane h.choose) else none) = some (lane p)
    rw [dif_pos h, hAddr h.choose_spec]
  have hOwn (s : slot) (R : PeriodicMovieClip M movie) (h : X s = some R) :
      ∃ p, s = address p ∧ R = lane p := by
    change (if he : owner s then some (lane he.choose) else none) = some R at h
    by_cases he : owner s
    · rw [dif_pos he] at h
      exact ⟨he.choose, he.choose_spec.symm, (Option.some.inj h).symm⟩
    · simp only [dif_neg he, reduceCtorEq] at h
  refine ⟨X, hRead, hOwn, ?_⟩
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs⟩
    cases he : X s with
    | none => simp only [he, occupiedFootprint, Option.elim_none, Finset.notMem_empty] at hs
    | some R =>
        obtain ⟨p, _, rfl⟩ := hOwn s R he
        exact ⟨p, by simpa only [he, occupiedFootprint, Option.elim_some] using hs⟩
  · rintro ⟨p, hp⟩
    exact ⟨address p, by simpa only [hRead, occupiedFootprint, Option.elim_some] using hp⟩

end ContinuousRectangleTilings.PreselectedTransverseLanes

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)

theorem priorFootprint_eq_active_keys (k : ℕ) :
    priorFootprint D k = Finset.univ.biUnion (fun p : {p : Key D // p.1.val < k} =>
      (parkedAt D p.val).outgoing.footprint.finsetCells) := by
  ext x
  simp only [priorFootprint_keys, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, hx⟩
    exact ⟨⟨p, hp⟩, hx⟩
  · rintro ⟨p, hx⟩
    exact ⟨p.val, p.property, hx⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch


