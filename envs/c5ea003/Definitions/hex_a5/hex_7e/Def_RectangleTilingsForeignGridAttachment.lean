-- Prove2me | Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
-- name    : RectangleTilingsForeignGridAttachment
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:23:00.601054+00:00
-- url     : https://prove2.me/theorems/a57e74d4-1352-50e1-b73c-581bf0dcb659
-- title:
--   RectangleTilingsForeignGridAttachment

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual coarse-grid neighbors at a free enclosure face. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

def enclosureFaceNeighborSite (E : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool) : Site 3 :=
  Function.update E.lower axis (if reflected then E.lower axis - 1 else E.upper axis)



theorem enclosureFaceNeighborSite_mem_exterior {ι : Type*}
    (ambient : HalfOpenLatticeBox 3) (I : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3)
    (r : ι) (hr : r ∈ I) (E : HalfOpenLatticeBox 3) (hE : obstacle r = E)
    (axis : Fin 3) (reflected : Bool) (hNested : E.IsNestedIn ambient)
    (hPos : ∀ j, E.lower j < E.upper j)
    (hFace : if reflected then ambient.lower axis < E.lower axis else E.upper axis < ambient.upper axis)
    (hClear : ∀ t ∈ I, t ≠ r → E.SeparatedBy (obstacle t) 1) :
    enclosureFaceNeighborSite E axis reflected ∈ cohortCommonExterior ambient I obstacle := by
  classical
  let u := enclosureFaceNeighborSite E axis reflected
  have hU (j : Fin 3) : ambient.lower j ≤ u j ∧ u j < ambient.upper j := by
    by_cases hj : j = axis
    · subst j
      cases reflected <;> simp only [u, enclosureFaceNeighborSite, Function.update_self, Bool.false_eq_true,
        if_false, if_true] at hFace ⊢ <;> have hn := hNested axis <;> have hp := hPos axis <;> omega
    · simpa only [u, enclosureFaceNeighborSite, Function.update_of_ne hj] using
        And.intro (hNested j).1 ((hPos j).trans_le (hNested j).2.2)
  have hCollar : u ∈ {x | ∀ j, max (ambient.lower j) (E.lower j - 1) ≤ x j ∧
      x j < min (ambient.upper j) (E.upper j + 1)} := by
    intro j
    have hj := hU j
    by_cases he : j = axis
    · subst j
      cases reflected <;> simp only [u, enclosureFaceNeighborSite, Function.update_self,
        Bool.false_eq_true, if_false, if_true] at hj ⊢ <;>
        have hp := hPos axis <;> constructor
      all_goals first | exact max_le (by omega) (by omega) | exact lt_min (by omega) (by omega)
    · simp only [u, enclosureFaceNeighborSite, Function.update_of_ne he]
      exact ⟨max_le (hNested j).1 (by omega),
        lt_min ((hPos j).trans_le (hNested j).2.2) (by have h := hPos j; omega)⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨(ambient.mem_finsetCells_iff _).mpr hU, ?_⟩
  intro h
  obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp h
  by_cases he : t = r
  · subst t
    rw [hE] at hu
    have hp := ((E.mem_finsetCells_iff _).mp hu) axis
    cases reflected <;> simp only [u, enclosureFaceNeighborSite, Function.update_self,
      Bool.false_eq_true, if_false, if_true] at hp <;> omega
  · exact Set.disjoint_left.mp (clipped_collar_avoids_box ambient E (obstacle t) (hClear t ht he))
      hCollar (((obstacle t).mem_finsetCells_iff _).mp hu)





end ContinuousRectangleTilings


