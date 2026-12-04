-- Prove2me | Definitions.hex_75.hex_70.Def_RectangleTilingsOrdinaryPriorBankStock
-- name    : RectangleTilingsOrdinaryPriorBankStock
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:23:18.055955+00:00
-- url     : https://prove2.me/theorems/75700390-b936-5d8c-b64b-b950468d2e8f
-- title:
--   RectangleTilingsOrdinaryPriorBankStock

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_c0.hex_59.Def_RectangleTilingsOwnedOrdinaryHistoryStock
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_38.hex_b6.Def_RectangleTilingsOwnedBankOrdinaryRecoding
import Definitions.hex_17.hex_1d.Def_RectangleTilingsOrdinaryParkingCertificates
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_85.hex_0d.Def_RectangleTilingsExactBankOccupancy
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_30.hex_be.Def_RectangleTilingsActualBankStockAtlas
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! The literal previously parked inventory consists of cap rods and
strictly earlier ordinary rods in their distinct preselected addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 8800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open OutsideCellBatch
open scoped Classical

structure PriorBankStock {M : ℕ+} {movie : Fin 4} {τ κ : Type} {mesh : ℕ+}
    {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
    {obs : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase A I J obs side gap margin)
    (slack : ℕ) (stock : PeriodicMovieClip M movie → Prop) (physical : Finset (Site 3)) where
  Key : Type
  finiteKey : Fintype Key
  address : Key ↪ τ
  original : Key → PeriodicMovieClip M movie
  parked : Key → PeriodicMovieClip M movie
  source : ∀ p, stock (original p)
  key_mem : ∀ p, address p ∈ I
  nested : ∀ p, (parked p).footprint.IsNestedIn (L.box (address p, (parked p).normal))
  inset : ∀ p, (parked p).BankInset (L.box (address p, (parked p).normal)) slack
  literalShape : ∀ p, ∃ shift : Site 3, shift (original p).normal = 0 ∧
    (parked p).normal = (original p).normal ∧
    (parked p).footprint = ((original p).translateFootprint shift).footprint
  cover : (@Finset.univ Key finiteKey).biUnion (fun p => (parked p).footprint.finsetCells) = physical

namespace PriorBankStock

variable {M : ℕ+} {movie : Fin 4} {τ κ : Type} {mesh : ℕ+}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {obs : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  {L : PreselectedTransverseLanes mesh phase A I J obs side gap margin}
  {slack : ℕ} {stock : PeriodicMovieClip M movie → Prop}

instance {B : Finset (Site 3)} (X : PriorBankStock L slack stock B) : Fintype X.Key := X.finiteKey

def empty : PriorBankStock L slack stock ∅ where
  Key := Empty
  finiteKey := inferInstance
  address := ⟨Empty.elim, by intro p; exact Empty.elim p⟩
  original := Empty.elim
  parked := Empty.elim
  source := fun p => Empty.elim p
  key_mem := fun p => Empty.elim p
  nested := fun p => Empty.elim p
  inset := fun p => Empty.elim p
  literalShape := fun p => Empty.elim p
  cover := by simp

def append {U V : Finset (Site 3)} (X : PriorBankStock L slack stock U) (Y : PriorBankStock L slack stock V)
    (hKeys : ∀ p q, X.address p ≠ Y.address q) : PriorBankStock L slack stock (U ∪ V) where
  Key := X.Key ⊕ Y.Key
  finiteKey := inferInstance
  address := {
    toFun := Sum.elim X.address Y.address
    inj' := by
      rintro (p | p) (q | q) h
      · exact congrArg Sum.inl (X.address.injective h)
      · exact (hKeys p q h).elim
      · exact (hKeys q p h.symm).elim
      · exact congrArg Sum.inr (Y.address.injective h) }
  original := Sum.elim X.original Y.original
  parked := Sum.elim X.parked Y.parked
  source := fun | .inl p => X.source p | .inr q => Y.source q
  key_mem := fun | .inl p => X.key_mem p | .inr q => Y.key_mem q
  nested := fun | .inl p => X.nested p | .inr q => Y.nested q
  inset := fun | .inl p => X.inset p | .inr q => Y.inset q
  literalShape := fun | .inl p => X.literalShape p | .inr q => Y.literalShape q
  cover := by
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, h⟩
      cases p with
      | inl p => exact Or.inl (X.cover ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, h⟩)
      | inr q => exact Or.inr (Y.cover ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, h⟩)
    · intro h
      rcases h with h | h
      · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (X.cover.symm ▸ h)
        exact ⟨.inl p, hp⟩
      · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (Y.cover.symm ▸ h)
        exact ⟨.inr p, hp⟩

def of_ordinaryPrefix {P : Finset (Box 4)} {start finish : ℤ} {C : LiteralMovieChronology start finish M}
    {ports terminal : ℕ} {address : Fin C.count × Fin ports ↪ τ}
    {union : Finset (Site 4)} (D : ∀ j : Fin C.count, OutsideCellBatch C movie A.finsetCells j)
    (index : ℕ) (owner : Fin C.count → Finset (Site 4))
    (history : ∀ j : Fin C.count, j.val < index →
      Nonempty (OwnedBankCell (P := P) L address stock terminal slack union (owner j) (D j))) :
    PriorBankStock L slack stock (priorFootprint D index) := by
  let cert (j : Fin C.count) (h : j.val < index) := (history j h).some
  let bankCert (j : Fin C.count) (h : j.val < index) := (cert j h).bank
  refine ⟨{p : OutsideCellBatch.Key D // p.1.val < index}, inferInstance,
    FixedBankCertificate.prefixKey D index bankCert, fun p => (originalAt D p.val).outgoing,
    fun p => (parkedAt D p.val).outgoing, ?_, ?_, ?_, ?_, ?_, (priorFootprint_eq_active_keys D index).symm⟩
  · intro p
    exact (cert p.val.1 p.property).originalStock p.val.2
  · exact FixedBankCertificate.prefixKey_mem D index bankCert
  · exact FixedBankCertificate.prefixKey_nested D index bankCert
  · intro p
    exact (cert p.val.1 p.property).parkedInset p.val.2
  · intro p
    exact (cert p.val.1 p.property).bank.parked_shape p.val.2





end PriorBankStock
end ContinuousRectangleTilings.ProjectedArray


