-- Prove2me | Definitions.hex_22.hex_c7.Def_RectangleTilingsCohortLayoutFamily
-- name    : RectangleTilingsCohortLayoutFamily
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:44:56.55008+00:00
-- url     : https://prove2.me/theorems/22c7be4e-f10f-51c5-865f-3c5fdefeaf1c
-- title:
--   RectangleTilingsCohortLayoutFamily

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
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Combine the actual disjoint cohort layouts while retaining every literal room and link. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.ProtectedNetworkLayout

variable {Z : Type} {V E : Z → Type} {g : ℤ}
  [∀ z, Fintype (V z)] [∀ z, Fintype (E z)]

private def familyOuterEquiv :
    ((Σ z, V z) ⊕ (Σ z, E z)) ≃ (Σ z, V z ⊕ E z) where
  toFun := fun
    | .inl ⟨z, v⟩ => ⟨z, .inl v⟩
    | .inr ⟨z, e⟩ => ⟨z, .inr e⟩
  invFun := fun
    | ⟨z, .inl v⟩ => .inl ⟨z, v⟩
    | ⟨z, .inr e⟩ => .inr ⟨z, e⟩
  left_inv := by rintro (⟨z, v⟩ | ⟨z, e⟩) <;> rfl
  right_inv := by rintro ⟨z, v | e⟩ <;> rfl

private theorem outerBox_subset_arena (L : ∀ z, ProtectedNetworkLayout (V z) (E z) g)
    (z : Z) (p : V z ⊕ E z) :
    ((L z).outerBox p).finsetCells ⊆ (L z).arena :=
  fun _ h => Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, h⟩

/-- All cohort rooms and literal links form a single geometric
layout. Connectivity is needed within each cohort when filling its
auxiliary cap, but exterior construction uses just this union. -/
def sigmaFamily (L : ∀ z, ProtectedNetworkLayout (V z) (E z) g)
    (hSep : Pairwise fun z u => Disjoint (L z).arena (L u).arena) :
    ProtectedNetworkLayout (Σ z, V z) (Σ z, E z) g where
  room := fun p => (L p.1).room p.2
  roomCore := fun p => (L p.1).roomCore p.2
  arms := fun p => (L p.1).arms p.2
  corridor := fun p => (L p.1).corridor p.2
  corridorCore := fun p => (L p.1).corridorCore p.2
  axis := fun p => (L p.1).axis p.2
  left := fun p => ⟨p.1, (L p.1).left p.2⟩
  right := fun p => ⟨p.1, (L p.1).right p.2⟩
  roomMargins := fun p => (L p.1).roomMargins p.2
  arms_valid := fun p => (L p.1).arms_valid p.2
  corridorShell := fun p => (L p.1).corridorShell p.2
  leftProfile := fun p => (L p.1).leftProfile p.2
  rightProfile := fun p => (L p.1).rightProfile p.2
  left_arm := fun p => (L p.1).left_arm p.2
  right_arm := fun p => (L p.1).right_arm p.2
  outer_disjoint := by
    intro p q hn
    let e : ((Σ z, V z) ⊕ (Σ z, E z)) ≃ (Σ z, V z ⊕ E z) := familyOuterEquiv
    have hDiff : e p ≠ e q := fun h => hn (e.injective h)
    have hOuter (r : (Σ z, V z) ⊕ (Σ z, E z)) :
        Sum.elim (fun v : Σ z, V z => (L v.1).room v.2) (fun t : Σ z, E z => (L t.1).corridor t.2) r =
          (L (e r).1).outerBox (e r).2 := by cases r <;> rfl
    rw [hOuter, hOuter]
    revert hDiff
    generalize e p = ep
    generalize e q = eq
    rintro h
    rcases ep with ⟨z, v⟩
    rcases eq with ⟨u, w⟩
    by_cases he : z = u
    · subst u
      exact (L z).outer_disjoint (fun eq => h (congrArg (fun x => (⟨z, x⟩ : Σ z, V z ⊕ E z)) eq))
    · exact (hSep he).mono (outerBox_subset_arena L z v) (outerBox_subset_arena L u w)





end ContinuousRectangleTilings.ProtectedNetworkLayout


