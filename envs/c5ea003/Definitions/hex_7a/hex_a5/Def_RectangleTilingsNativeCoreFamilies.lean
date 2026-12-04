-- Prove2me | Definitions.hex_7a.hex_a5.Def_RectangleTilingsNativeCoreFamilies
-- name    : RectangleTilingsNativeCoreFamilies
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:45:31.411479+00:00
-- url     : https://prove2.me/theorems/7aa5d96c-845d-5ca2-9ce9-21317e5b6d7b
-- title:
--   RectangleTilingsNativeCoreFamilies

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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Exact finite families of native and regular periodic core bricks. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Keep every literal constituent of a finite collection of disjoint
periodic covers. The canonical list size is their sum. -/
def CohortCoreCover.biUnion {I : Type*} {M width : ℕ} (S : Finset I)
    (U : I → Finset (Site 3)) (C : ∀ t : ↥S, CohortCoreCover M width (U t))
    (hDis : (S : Set I).PairwiseDisjoint U) : CohortCoreCover M width (S.biUnion U) := by
  classical
  let V := (t : ↥S) × Fin (C t).count
  refine CohortCoreCover.ofIndexed (ι := V) (fun x => (C x.1).box x.2)
    (fun x => (C x.1).fat x.2) (fun x => (C x.1).periodic x.2) ?_ ?_
  · rintro ⟨t, u⟩ ⟨s, v⟩ h
    by_cases ht : t = s
    · subst s
      exact (C t).disjoint (fun he => h (by cases he; rfl))
    · exact (hDis t.property s.property (fun he => ht (Subtype.ext he))).mono
        ((C t).box_subset u) ((C s).box_subset v)
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨t, u⟩, hx⟩
      exact ⟨t, t.property, (C t).box_subset u hx⟩
    · rintro ⟨t, ht, hx⟩
      let u : ↥S := ⟨t, ht⟩
      change x ∈ U u at hx
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp ((C u).cover.symm ▸ hx)
      exact ⟨⟨u, v⟩, hv⟩

end ContinuousRectangleTilings


