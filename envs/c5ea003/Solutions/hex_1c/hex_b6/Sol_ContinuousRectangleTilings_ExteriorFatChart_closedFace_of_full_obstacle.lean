-- Prove2me | solution 1 for ContinuousRectangleTilings.ExteriorFatChart.closedFace_of_full_obstacle
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:02:41.17179+00:00
-- url     : https://prove2.me/submissions/4ad19dec-173a-4925-ba8e-93fac98f4128

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A literal receiver fragment remains a legal hole in an enlarged exterior collar. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

/-- An obstacle on the other side of the entire face precludes an
exterior chart edge across that face. -/
theorem ExteriorFatChart.closedFace_of_full_obstacle_p2mProof_f732ca854c9f {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) (v : Fin A.count)
    (R : HalfOpenLatticeBox 3) (j : Fin 3) (upper : Bool)
    (hOmit : Disjoint region R.finsetCells) (hR : ∀ k, R.lower k < R.upper k)
    (hTrans : ∀ k ≠ j, R.lower k ≤ (A.cell v).lower k ∧ (A.cell v).upper k ≤ R.upper k)
    (hMeet : if upper then (A.cell v).upper j = R.lower j else (A.cell v).lower j = R.upper j) :
    A.closedFace v j upper := by
  intro w hAdj
  obtain ⟨k, hContact, hOverlap⟩ := hAdj
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hMeet ⊢
  · intro hEqual
    have hk : k = j := by
      by_contra hn
      have hh := hOverlap j (Ne.symm hn)
      have hl := le_max_left ((A.cell v).lower j) ((A.cell w).lower j)
      have hu := min_le_right ((A.cell v).upper j) ((A.cell w).upper j)
      omega
    subst k
    let p : Site 3 := fun k => if k = j then (A.cell w).upper j - 1
      else max ((A.cell v).lower k) ((A.cell w).lower k)
    have hpW : p ∈ (A.cell w).finsetCells := by
      apply ((A.cell w).mem_finsetCells_iff p).mpr
      intro k
      by_cases hk : k = j
      · subst k
        simp only [p, if_true]
        have hf := A.width w j
        omega
      · have hh := hOverlap k hk
        simp only [p, if_neg hk, le_max_right, true_and]
        have hu := min_le_right ((A.cell v).upper k) ((A.cell w).upper k)
        omega
    have hpR : p ∈ R.finsetCells := by
      apply (R.mem_finsetCells_iff p).mpr
      intro k
      by_cases hk : k = j
      · subst k
        simp only [p, if_true]
        have hr := hR j
        omega
      · have hh := hOverlap k hk
        have ⟨hl, hu⟩ := hTrans k hk
        have hm := min_le_left ((A.cell v).upper k) ((A.cell w).upper k)
        simp only [p, if_neg hk]
        exact ⟨hl.trans (le_max_left _ _), by omega⟩
    exact Finset.disjoint_left.mp hOmit (A.cell_subset w hpW) hpR
  · intro hEqual
    have hk : k = j := by
      by_contra hn
      have hh := hOverlap j (Ne.symm hn)
      have hl := le_max_right ((A.cell v).lower j) ((A.cell w).lower j)
      have hu := min_le_left ((A.cell v).upper j) ((A.cell w).upper j)
      omega
    subst k
    let p : Site 3 := fun k => if k = j then (A.cell w).lower j
      else max ((A.cell v).lower k) ((A.cell w).lower k)
    have hpW : p ∈ (A.cell w).finsetCells := by
      apply ((A.cell w).mem_finsetCells_iff p).mpr
      intro k
      by_cases hk : k = j
      · subst k
        simp only [p, if_true, le_refl, true_and]
        have hf := A.width w j
        omega
      · have hh := hOverlap k hk
        simp only [p, if_neg hk, le_max_right, true_and]
        have hu := min_le_right ((A.cell v).upper k) ((A.cell w).upper k)
        omega
    have hpR : p ∈ R.finsetCells := by
      apply (R.mem_finsetCells_iff p).mpr
      intro k
      by_cases hk : k = j
      · subst k
        simp only [p, if_true]
        have hr := hR j
        omega
      · have hh := hOverlap k hk
        have ⟨hl, hu⟩ := hTrans k hk
        have hm := min_le_left ((A.cell v).upper k) ((A.cell w).upper k)
        simp only [p, if_neg hk]
        exact ⟨hl.trans (le_max_left _ _), by omega⟩
    exact Finset.disjoint_left.mp hOmit (A.cell_subset w hpW) hpR



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ExteriorFatChart.closedFace_of_full_obstacle_p2mProof_f732ca854c9f := @ContinuousRectangleTilings.ExteriorFatChart.closedFace_of_full_obstacle_p2mProof_f732ca854c9f
