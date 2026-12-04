-- Prove2me | solution 1 for ContinuousRectangleTilings.ExteriorFatChart.attach_corridorSleeves
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:54:48.216005+00:00
-- url     : https://prove2.me/submissions/6ce244bf-da7d-4809-8d85-61087ed3aa44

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
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Theorems.hex_a1.hex_4c.Thm_ContinuousRectangleTilings_exists_foreignAnnularChart_with_cells
import Theorems.hex_c9.hex_7b.Thm_ContinuousRectangleTilings_ExteriorFatChart_attach_preserving

/-! Attach the actual lateral arm sleeves without moving the marked outlet cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

theorem FatRectangularFaceAdjacent.of_unit_contact_with_cut_gap
    {g : ℤ} {A B : HalfOpenLatticeBox 3} {x y : Site 3} (hx : x ∈ A.cells) (hy : y ∈ B.cells)
    (hDisjoint : Disjoint A.cells B.cells) (hStep : WireGridAdjacent x y)
    (levels : Fin 3 → Finset ℤ)
    (hA : ∀ j, A.lower j ∈ levels j ∧ A.upper j ∈ levels j)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hGap : ∀ j l u, l ∈ levels j → u ∈ levels j → l < u → g ≤ u - l) :
    FatRectangularFaceAdjacent g A B := by
  obtain ⟨axis, hNormal, hOther⟩ := hStep
  have hxN := hx axis
  have hyN := hy axis
  have hNoY : ¬ (A.lower axis ≤ y axis ∧ y axis < A.upper axis) := by
    intro h
    apply Set.disjoint_left.mp hDisjoint _ hy
    intro j
    by_cases hj : j = axis
    · simpa only [hj] using h
    · rw [← hOther j hj]
      exact hx j
  have hNoX : ¬ (B.lower axis ≤ x axis ∧ x axis < B.upper axis) := by
    intro h
    apply Set.disjoint_left.mp hDisjoint hx
    intro j
    by_cases hj : j = axis
    · simpa only [hj] using h
    · rw [hOther j hj]
      exact hy j
  refine ⟨axis, ?_, ?_⟩
  · rcases hNormal with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro j hj
    have hl : max (A.lower j) (B.lower j) ∈ levels j := by
      rw [max_def]
      split
      · exact (hB j).1
      · exact (hA j).1
    have hu : min (A.upper j) (B.upper j) ∈ levels j := by
      rw [min_def]
      split
      · exact (hA j).2
      · exact (hB j).2
    have hxa := hx j
    have hxb := hy j
    rw [← hOther j hj] at hxb
    exact hGap j _ _ hl hu ((max_le hxa.1 hxb.1).trans_lt (lt_min hxa.2 hxb.2))

private theorem annularCell_endpoint_subset {outer inner : HalfOpenLatticeBox 3}
    (levels : Fin 3 → Finset ℤ)
    (ho : ∀ j, outer.lower j ∈ levels j ∧ outer.upper j ∈ levels j)
    (hi : ∀ j, inner.lower j ∈ levels j ∧ inner.upper j ∈ levels j)
    (c : Fin 3 → Option Bool) (j : Fin 3) :
    (annularGridCell outer inner c).lower j ∈ levels j ∧ (annularGridCell outer inner c).upper j ∈ levels j := by
  cases he : c j with
  | none => simpa only [annularGridCell, annularGridInterval, he] using hi j
  | some b =>
    cases b
    · simpa only [annularGridCell, annularGridInterval, he] using And.intro (ho j).1 (hi j).1
    · simpa only [annularGridCell, annularGridInterval, he] using And.intro (hi j).2 (ho j).2

/-- Reinsert all actual sleeves. Each uses one available lattice step
across the roof of its original arm. Later attachment preserves the
original marked far cell and consumes no new native aperture. -/
theorem ExteriorFatChart.attach_corridorSleeves_p2mProof_6bb9ed940a19 {I : Type} [Fintype I] {fat : ℕ}
    {U : Finset (Site 3)} (A : ExteriorFatChart fat U) (hFat : 0 < fat)
    (arm core : I → HalfOpenLatticeBox 3) (axis : I → Fin 3)
    (shell : ∀ t, StraightCorridorShell (arm t) (core t) (axis t) (fat : ℤ))
    (hOutside : ∀ t, Disjoint U (arm t).finsetCells)
    (hPair : Pairwise fun t u => Disjoint (arm t).finsetCells (arm u).finsetCells)
    (levels : Fin 3 → Finset ℤ)
    (hA : ∀ v j, (A.cell v).lower j ∈ levels j ∧ (A.cell v).upper j ∈ levels j)
    (hArm : ∀ t j, (arm t).lower j ∈ levels j ∧ (arm t).upper j ∈ levels j)
    (hCore : ∀ t j, (core t).lower j ∈ levels j ∧ (core t).upper j ∈ levels j)
    (hGap : ∀ j l u, l ∈ levels j → u ∈ levels j → l < u → (fat : ℤ) ≤ u - l)
    (hContact : ∀ t, ∃ x ∈ (arm t).cells \ (core t).cells, ∃ y ∈ U, WireGridAdjacent y x) :
    let sleeve (t : I) := (arm t).finsetCells \ (core t).finsetCells
    ∃ B : ExteriorFatChart fat (U ∪ Finset.univ.biUnion sleeve),
      B.count ≤ A.count + 27 * Fintype.card I ∧
      ∀ v : Fin A.count, ∃ w, B.cell w = A.cell v := by
  classical
  intro sleeve
  have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
  have make (t : I) : ∃ B : ExteriorFatChart fat (sleeve t), B.count ≤ 27 ∧
      ∀ q, AnnularGridValid (arm t) (core t) q →
        ∃ v, B.cell v = annularGridCell (arm t) (core t) q := by
    have hN := (shell t).nested hf.le
    have hBox (j : Fin 3) : (fat : ℤ) ≤ (core t).upper j - (core t).lower j := by
      by_cases hj : j = axis t
      · subst j
        rw [(shell t).upper_end, (shell t).lower_end]
        exact (shell t).length
      · exact (shell t).transverse j hj none
    have low (j : Fin 3) : (core t).lower j - (arm t).lower j = 0 ∨
        (fat : ℤ) ≤ (core t).lower j - (arm t).lower j := by
      by_cases hj : j = axis t
      · subst j
        exact Or.inl (sub_eq_zero.mpr (shell t).lower_end)
      · exact Or.inr ((shell t).transverse j hj (some false))
    have upper (j : Fin 3) : (arm t).upper j - (core t).upper j = 0 ∨
        (fat : ℤ) ≤ (arm t).upper j - (core t).upper j := by
      by_cases hj : j = axis t
      · subst j
        exact Or.inl (sub_eq_zero.mpr (shell t).upper_end.symm)
      · exact Or.inr ((shell t).transverse j hj (some true))
    have hSides (a : Fin 3) : ∃ j k : Fin 3, j ≠ a ∧ k ≠ a ∧ j ≠ k := by
      fin_cases a
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    obtain ⟨j, k, hj, hk, hjk⟩ := hSides (axis t)
    have hA₁ : (fat : ℤ) ≤ (core t).lower j - (arm t).lower j := (shell t).transverse j hj (some false)
    have hA₂ : (fat : ℤ) ≤ (core t).lower k - (arm t).lower k := (shell t).transverse k hk (some false)
    exact exists_foreignAnnularChart_with_cells (arm t) (core t) fat hf hN hBox low upper
      ⟨j, k, hjk, Or.inl (by omega), Or.inl (by omega)⟩
  choose patch hCount hLook using make
  have hAttaches (t : I) : ∃ v w, FatRectangularFaceAdjacent fat (A.cell v) ((patch t).cell w) := by
    obtain ⟨x, hx, y, hy, hStep⟩ := hContact t
    have hx' : x ∈ (arm t).finsetCells \ (core t).finsetCells :=
      Finset.mem_sdiff.mpr ⟨((arm t).mem_finsetCells_iff x).mpr hx.1,
        fun h => hx.2 (((core t).mem_finsetCells_iff x).mp h)⟩
    have hUnion := annularGridCells_cover ((shell t).nested hf.le)
    obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp (hUnion.symm ▸ hx')
    obtain ⟨w, hw⟩ := hLook t q ((mem_annularGridChoices _ _ _).mp hq)
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (A.cover.symm ▸ hy)
    have hD : Disjoint (A.cell v).cells (annularGridCell (arm t) (core t) q).cells := by
      apply Set.disjoint_left.mpr
      intro z h1 h2
      have hmem := ((annularGridCell (arm t) (core t) q).mem_finsetCells_iff z).mpr h2
      exact Finset.disjoint_left.mp (hOutside t) (A.cell_subset v (((A.cell v).mem_finsetCells_iff z).mpr h1))
        (Finset.mem_sdiff.mp (hUnion ▸ Finset.mem_biUnion.mpr ⟨q, hq, hmem⟩)).1
    refine ⟨v, w, ?_⟩
    rw [hw]
    exact FatRectangularFaceAdjacent.of_unit_contact_with_cut_gap (((A.cell v).mem_finsetCells_iff y).mp hv)
      (((annularGridCell (arm t) (core t) q).mem_finsetCells_iff x).mp hu)
      hD hStep levels (hA v) (annularCell_endpoint_subset levels (hArm t) (hCore t) q) hGap
  obtain ⟨B, hN, hCells, _⟩ := A.attach_preserving sleeve patch
    (fun t => (hOutside t).mono_right Finset.sdiff_subset)
    (fun t u h => (hPair h).mono Finset.sdiff_subset Finset.sdiff_subset) hAttaches
  refine ⟨B, ?_, hCells⟩
  rw [hN]
  apply Nat.add_le_add_left
  have h := Finset.sum_le_sum (fun t (_ : t ∈ (Finset.univ : Finset I)) => hCount t)
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] using h

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ExteriorFatChart.attach_corridorSleeves_p2mProof_6bb9ed940a19 := @ContinuousRectangleTilings.ExteriorFatChart.attach_corridorSleeves_p2mProof_6bb9ed940a19
