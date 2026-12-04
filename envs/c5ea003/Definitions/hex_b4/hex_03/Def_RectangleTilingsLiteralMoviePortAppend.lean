-- Prove2me | Definitions.hex_b4.hex_03.Def_RectangleTilingsLiteralMoviePortAppend
-- name    : RectangleTilingsLiteralMoviePortAppend
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:02:20.62948+00:00
-- url     : https://prove2.me/theorems/b403dc8f-1dcf-5046-bdb1-dec7c2986454
-- title:
--   RectangleTilingsLiteralMoviePortAppend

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_97.hex_33.Def_RectangleTilingsProtectedRunBatchParkingKeys
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-! Same-face batches retain the exact original index and clip of each port. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (A : LiteralMoviePorts M movie face upper leftBound forward U)
  (B : LiteralMoviePorts M movie face upper rightBound forward V)

theorem box_subset (p : Fin A.count) : (A.box p).finsetCells ⊆ U := by
  intro u hu
  rw [← A.cover]
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩

def append (hDis : Disjoint U V) :
    LiteralMoviePorts M movie face upper (leftBound + rightBound) forward (U ∪ V) := by
  classical
  let index : Fin (A.count + B.count) ≃ Fin A.count ⊕ Fin B.count := finSumFinEquiv.symm
  let box : Fin A.count ⊕ Fin B.count → HalfOpenLatticeBox 4 := Sum.elim A.box B.box
  let normal : Fin A.count ⊕ Fin B.count → Fin 4 := Sum.elim A.normal B.normal
  refine ⟨A.count + B.count, Nat.add_le_add A.count_le B.count_le, box ∘ index,
    normal ∘ index, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    cases h : index j with
    | inl p => simpa [box, normal, h] using A.normal_ne p
    | inr p => simpa [box, normal, h] using B.normal_ne p
  · intro j
    cases h : index j with
    | inl p => simpa [box, normal, h] using A.normal_pos p
    | inr p => simpa [box, normal, h] using B.normal_pos p
  · intro j
    cases h : index j with
    | inl p => simpa [box, normal, h] using A.periodic p
    | inr p => simpa [box, normal, h] using B.periodic p
  · intro j k
    cases h : index j with
    | inl p => simpa [box, normal, h] using A.transverse p k
    | inr p => simpa [box, normal, h] using B.transverse p k
  · intro j
    cases h : index j with
    | inl p => simpa [box, h] using A.on_face p
    | inr p => simpa [box, h] using B.on_face p
  · intro j k hne
    have hIndex : index j ≠ index k := fun he => hne (index.injective he)
    cases hj : index j <;> cases hk : index k
    · exact (by simpa [box, hj, hk] using A.disjoint (by simpa [hj, hk] using hIndex))
    · simpa [box, hj, hk] using hDis.mono (A.box_subset _) (B.box_subset _)
    · simpa [box, hj, hk] using hDis.symm.mono (B.box_subset _) (A.box_subset _)
    · exact (by simpa [box, hj, hk] using B.disjoint (by simpa [hj, hk] using hIndex))
  · ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply,
      Finset.mem_union]
    constructor
    · rintro ⟨j, hj⟩
      cases h : index j with
      | inl p => exact Or.inl (A.box_subset p (by simpa [box, h] using hj))
      | inr p => exact Or.inr (B.box_subset p (by simpa [box, h] using hj))
    · intro hu
      rcases hu with hU | hV
      · rw [← A.cover] at hU
        obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hU
        exact ⟨index.symm (Sum.inl p), by simpa [box] using hp⟩
      · rw [← B.cover] at hV
        obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hV
        exact ⟨index.symm (Sum.inr p), by simpa [box] using hp⟩

def appendIndex (hDis : Disjoint U V) : Fin (A.append B hDis).count ≃ Fin A.count ⊕ Fin B.count :=
  finSumFinEquiv.symm











def weakenBounds {upper' bound' : ℕ} (hUpper : upper ≤ upper') (hCount : leftBound ≤ bound') :
    LiteralMoviePorts M movie face upper' bound' forward U where
  count := A.count
  count_le := A.count_le.trans hCount
  box := A.box
  normal := A.normal
  normal_ne := A.normal_ne
  normal_pos := A.normal_pos
  periodic := A.periodic
  transverse p j hj := ⟨(A.transverse p j hj).1,
    (A.transverse p j hj).2.trans (Int.ofNat_le.mpr hUpper)⟩
  on_face := A.on_face
  disjoint := A.disjoint
  cover := A.cover



end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts


