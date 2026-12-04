-- Prove2me | solution 1 for ContinuousRectangleTilings.ExteriorFatChart.face_of_wide_partial_interface
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:18:58.0837+00:00
-- url     : https://prove2.me/submissions/b9841760-9825-4897-9f73-57ca9fa25fed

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
import Mathlib.Tactic.FinCases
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
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Attach reflected open-corner patches along a sufficiently wide part of the far face. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

/-- A finite family of short intervals cannot use every integer in a
longer candidate interval. This also applies to empty clipped intervals. -/
private theorem exists_outside_thin_intervals {ι : Type*} [Fintype ι]
    (l u : ι → ℤ) (g : ℕ) (L U : ℤ) (h : ((Fintype.card ι * g : ℕ) : ℤ) < U - L) :
    ∃ x ∈ Finset.Ico L U, ∀ i, u i - l i < (g : ℤ) → x ∉ Finset.Ico (l i) (u i) := by
  classical
  let bad : ι → Finset ℤ := fun i => if u i - l i < (g : ℤ) then Finset.Ico (l i) (u i) else ∅
  have hc (i : ι) : (bad i).card ≤ g := by
    by_cases hi : u i - l i < (g : ℤ)
    · simpa [bad, hi, Int.card_Ico] using Int.toNat_le.mpr hi.le
    · simp [bad, hi]
  let B := Finset.univ.biUnion bad
  have hb : B.card ≤ Fintype.card ι * g := calc
    _ ≤ ∑ i : ι, (bad i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : ι, g := Finset.sum_le_sum (fun i _ => hc i)
    _ = _ := by simp
  have hB : B.card < (Finset.Ico L U).card := by
    rw [Int.card_Ico]
    have hi : 0 ≤ U - L := by omega
    omega
  obtain ⟨x, hx, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  refine ⟨x, hx, fun i hi hmem => hn ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa [bad, hi] using hmem⟩

/-- A local patch can attach through a rectangle that occupies only a
portion of its free face. Its tangential overlap with one local cell
has the required width once the common window is long enough in both
tangential directions. -/
theorem ExteriorFatChart.face_of_wide_partial_interface_p2mProof_80fe76e6c358
    {fat : ℕ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (enclosure neighbor : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hFat : 0 < fat) (hNested : region ⊆ enclosure.finsetCells)
    (hMeet : if reflected then enclosure.lower axis = neighbor.upper axis
      else enclosure.upper axis = neighbor.lower axis)
    (hWindow : ∀ j ≠ axis, ((A.count * fat : ℕ) : ℤ) <
      min (enclosure.upper j) (neighbor.upper j) - max (enclosure.lower j) (neighbor.lower j))
    (hFree : ∀ x ∈ enclosure.finsetCells, (if reflected then x axis = enclosure.lower axis
      else x axis + 1 = enclosure.upper axis) → x ∈ region)
    (hInside : enclosure.lower axis < enclosure.upper axis) :
    ∃ v, FatRectangularFaceAdjacent fat neighbor (A.cell v) := by
  classical
  let anchor := if reflected then enclosure.lower axis else enclosure.upper axis - 1
  let l (i : Fin A.count) (j : Fin 3) := max ((A.cell i).lower j) (neighbor.lower j)
  let u (i : Fin A.count) (j : Fin 3) := min ((A.cell i).upper j) (neighbor.upper j)
  have hChoice (j : Fin 3) (hj : j ≠ axis) : ∃ x : ℤ,
      x ∈ Finset.Ico (max (enclosure.lower j) (neighbor.lower j))
        (min (enclosure.upper j) (neighbor.upper j)) ∧
      ∀ i : Fin A.count, u i j - l i j < (fat : ℤ) → x ∉ Finset.Ico (l i j) (u i j) := by
    exact exists_outside_thin_intervals (fun i => l i j) (fun i => u i j) fat _ _
      (by simpa using hWindow j hj)
  let x (j : Fin 3) : ℤ := if hj : j ≠ axis then (hChoice j hj).choose else anchor
  have hx (j : Fin 3) (hj : j ≠ axis) :
      x j ∈ Finset.Ico (max (enclosure.lower j) (neighbor.lower j))
        (min (enclosure.upper j) (neighbor.upper j)) ∧
      ∀ i : Fin A.count, u i j - l i j < (fat : ℤ) → x j ∉ Finset.Ico (l i j) (u i j) := by
    simpa only [x, dif_pos hj] using (hChoice j hj).choose_spec
  have hxa : x axis = anchor := dif_neg (not_not_intro rfl)
  have hEncl : x ∈ enclosure.finsetCells := by
    apply (enclosure.mem_finsetCells_iff _).mpr
    intro j
    by_cases hj : j = axis
    · subst j
      rw [hxa]
      cases reflected <;> simp [anchor] <;> omega
    · obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp (hx j hj).1
      exact ⟨(le_max_left _ _).trans hl, hu.trans_le (min_le_left _ _)⟩
  have hPlane : if reflected then x axis = enclosure.lower axis
      else x axis + 1 = enclosure.upper axis := by
    rw [hxa]
    cases reflected <;> simp [anchor]
  have hMem := hFree x hEncl hPlane
  rw [← A.cover] at hMem
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hMem
  have hvx := ((A.cell v).mem_finsetCells_iff _).mp hv
  have hSub : (A.cell v).finsetCells ⊆ enclosure.finsetCells :=
    (A.cell_subset v).trans hNested
  have hWide (j : Fin 3) : (A.cell v).lower j < (A.cell v).upper j := by
    have h := A.width v j
    omega
  refine ⟨v, axis, ?_, ?_⟩
  · cases reflected
    · right
      let last : Site 3 := fun j => (A.cell v).upper j - 1
      have hLast : last ∈ (A.cell v).finsetCells := by
        apply ((A.cell v).mem_finsetCells_iff _).mpr
        intro j
        have h := hWide j
        change (A.cell v).lower j ≤ (A.cell v).upper j - 1 ∧
          (A.cell v).upper j - 1 < (A.cell v).upper j
        omega
      have hU := (enclosure.mem_finsetCells_iff _ |>.mp (hSub hLast) axis).2
      change (A.cell v).upper axis - 1 < enclosure.upper axis at hU
      have hu := (hvx axis).2
      simp only [Bool.false_eq_true, if_false] at hMeet hPlane
      omega
    · left
      have hLow : (A.cell v).lower ∈ (A.cell v).finsetCells :=
        ((A.cell v).mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hWide j⟩)
      have hL := (enclosure.mem_finsetCells_iff _ |>.mp (hSub hLow) axis).1
      have hl := (hvx axis).1
      simp only [if_true] at hMeet hPlane
      omega
  · intro j hj
    rw [min_comm, max_comm]
    change (fat : ℤ) ≤ u v j - l v j
    apply le_of_not_gt
    intro hf
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp (hx j hj).1
    apply (hx j hj).2 v hf
    exact Finset.mem_Ico.mpr ⟨max_le (hvx j).1 ((le_max_right _ _).trans hl),
      lt_min (hvx j).2 (hu.trans_le (min_le_right _ _))⟩



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ExteriorFatChart.face_of_wide_partial_interface_p2mProof_80fe76e6c358 := @ContinuousRectangleTilings.ExteriorFatChart.face_of_wide_partial_interface_p2mProof_80fe76e6c358
