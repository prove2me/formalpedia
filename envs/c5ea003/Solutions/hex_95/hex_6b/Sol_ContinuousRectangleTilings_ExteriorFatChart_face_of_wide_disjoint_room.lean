-- Prove2me | solution 1 for ContinuousRectangleTilings.ExteriorFatChart.face_of_wide_disjoint_room
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:39:12.400633+00:00
-- url     : https://prove2.me/submissions/01dd754f-46a5-4016-8385-38546240e313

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
import Definitions.hex_ff.hex_f6.Def_RectangleTilingsWholeRoomAttachment
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Whole native rooms can be retained as actual cells of an exterior chart.
The attachment uses finite interval avoidance, not an assumed global cut grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

private theorem wholeRoom_outside_thin_intervals {ι : Type*} [Fintype ι]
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

/-- If a whole face of a disjoint room is exposed to a finite chart,
and both tangential sides dominate the number of chart cells, some
actual chart cell has a fat rectangular contact with that room. -/
theorem ExteriorFatChart.face_of_wide_disjoint_room_p2mProof_c804721e70cb
    {fat : ℕ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (W : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hPos : ∀ j, W.lower j < W.upper j)
    (hWide : ∀ j ≠ axis, ((A.count * fat : ℕ) : ℤ) < W.upper j - W.lower j)
    (hDis : Disjoint region W.finsetCells)
    (hFree : ∀ x : Site 3, (∀ j ≠ axis, W.lower j ≤ x j ∧ x j < W.upper j) →
      x axis = (if reflected then W.lower axis - 1 else W.upper axis) → x ∈ region) :
    ∃ v, FatRectangularFaceAdjacent fat (A.cell v) W := by
  classical
  let l (i : Fin A.count) (j : Fin 3) := max ((A.cell i).lower j) (W.lower j)
  let u (i : Fin A.count) (j : Fin 3) := min ((A.cell i).upper j) (W.upper j)
  have hChoice (j : Fin 3) (hj : j ≠ axis) : ∃ x ∈ Finset.Ico (W.lower j) (W.upper j),
      ∀ i : Fin A.count, u i j - l i j < (fat : ℤ) → x ∉ Finset.Ico (l i j) (u i j) :=
    wholeRoom_outside_thin_intervals (fun i => l i j) (fun i => u i j) fat _ _
      (by simpa using hWide j hj)
  let x (j : Fin 3) : ℤ := if hj : j ≠ axis then (hChoice j hj).choose
    else if reflected then W.lower axis - 1 else W.upper axis
  have hx (j : Fin 3) (hj : j ≠ axis) :
      x j ∈ Finset.Ico (W.lower j) (W.upper j) ∧
      ∀ i : Fin A.count, u i j - l i j < (fat : ℤ) → x j ∉ Finset.Ico (l i j) (u i j) := by
    simpa only [x, dif_pos hj] using (hChoice j hj).choose_spec
  have hxa : x axis = (if reflected then W.lower axis - 1 else W.upper axis) :=
    dif_neg (not_not_intro rfl)
  have hxW (j : Fin 3) (hj : j ≠ axis) : W.lower j ≤ x j ∧ x j < W.upper j :=
    Finset.mem_Ico.mp (hx j hj).1
  have hMem := hFree x hxW hxa
  have hCover := hMem
  rw [← A.cover] at hCover
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hCover
  have hvx := ((A.cell v).mem_finsetCells_iff _).mp hv
  refine ⟨v, axis, ?_, ?_⟩
  · cases reflected
    · right
      simp only [Bool.false_eq_true, if_false] at hxa
      have hL := (hvx axis).1
      have hU := (hvx axis).2
      by_contra he
      have hLess : (A.cell v).lower axis < W.upper axis := by omega
      let y := Function.update x axis (W.upper axis - 1)
      have hyW : y ∈ W.finsetCells := by
        apply (W.mem_finsetCells_iff _).mpr
        intro j
        by_cases hj : j = axis
        · subst j
          simp only [y, Function.update_self]
          have hp := hPos axis
          omega
        · simpa only [y, Function.update_of_ne hj] using hxW j hj
      have hyA : y ∈ (A.cell v).finsetCells := by
        apply ((A.cell v).mem_finsetCells_iff _).mpr
        intro j
        by_cases hj : j = axis
        · subst j
          simp only [y, Function.update_self]
          omega
        · simpa only [y, Function.update_of_ne hj] using hvx j
      exact Finset.disjoint_left.mp hDis (A.cell_subset v hyA) hyW
    · left
      simp only [if_true] at hxa
      have hL := (hvx axis).1
      have hU := (hvx axis).2
      by_contra he
      have hLess : W.lower axis < (A.cell v).upper axis := by omega
      let y := Function.update x axis (W.lower axis)
      have hyW : y ∈ W.finsetCells := by
        apply (W.mem_finsetCells_iff _).mpr
        intro j
        by_cases hj : j = axis
        · subst j
          simp only [y, Function.update_self]
          exact ⟨le_rfl, hPos axis⟩
        · simpa only [y, Function.update_of_ne hj] using hxW j hj
      have hyA : y ∈ (A.cell v).finsetCells := by
        apply ((A.cell v).mem_finsetCells_iff _).mpr
        intro j
        by_cases hj : j = axis
        · subst j
          simp only [y, Function.update_self]
          omega
        · simpa only [y, Function.update_of_ne hj] using hvx j
      exact Finset.disjoint_left.mp hDis (A.cell_subset v hyA) hyW
  · intro j hj
    change (fat : ℤ) ≤ u v j - l v j
    apply le_of_not_gt
    intro hf
    apply (hx j hj).2 v hf
    exact Finset.mem_Ico.mpr ⟨max_le (hvx j).1 (hxW j hj).1,
      lt_min (hvx j).2 (hxW j hj).2⟩





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ExteriorFatChart.face_of_wide_disjoint_room_p2mProof_c804721e70cb := @ContinuousRectangleTilings.ExteriorFatChart.face_of_wide_disjoint_room_p2mProof_c804721e70cb
