-- Prove2me | solution 1 for ContinuousRectangleTilings.PrivateColumnComb.planar_exterior_connected
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:28:04.886686+00:00
-- url     : https://prove2.me/submissions/5aaaaf79-1bca-4df5-97cb-4662b706113f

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_c5.hex_89.Def_RectangleTilingsPrivateCombPlanarExterior
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_a2.hex_76.Def_RectangleTilingsCombPlacement

/-! Actual lattice paths inside the three-box terminal escape. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes





theorem RegionUnitAdjacent.symm {d : ℕ} (U : Finset (Site d)) : Symmetric (RegionUnitAdjacent U) := by
  intro u v h
  obtain ⟨j, hj, he⟩ := h.2.2
  refine ⟨h.2.1, h.1, j, hj.symm, fun i hi => (he i hi).symm⟩









end ContinuousRectangleTilings.TerminalEscapes

end

/-! Literal exterior rays for the boundary-attached three-box escape. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes











theorem line_source_mem {d : ℕ} (p q : Site d) : p ∈ (lineBox p q).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  have hm := le_max_left (p j) (q j)
  exact ⟨min_le_left _ _, by change p j < max (p j) (q j) + 1; omega⟩

theorem line_target_mem {d : ℕ} (p q : Site d) : q ∈ (lineBox p q).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  have hm := le_max_right (p j) (q j)
  exact ⟨min_le_right _ _, by change q j < max (p j) (q j) + 1; omega⟩

theorem line_path {d : ℕ} (U : Finset (Site d)) (p q : Site d)
    (hSafe : (lineBox p q).finsetCells ⊆ U) :
    Relation.ReflTransGen (RegionUnitAdjacent U) p q := by
  apply Relation.ReflTransGen.mono ?_ ((lineBox p q).unit_connected
    (((lineBox p q).mem_finsetCells_iff p).mp (line_source_mem p q))
    (((lineBox p q).mem_finsetCells_iff q).mp (line_target_mem p q)))
  intro x z h
  exact ⟨hSafe (((lineBox p q).mem_finsetCells_iff x).mpr h.1),
    hSafe (((lineBox p q).mem_finsetCells_iff z).mpr h.2.1), h.2.2⟩































end ContinuousRectangleTilings.TerminalEscapes

end

/-! Actual planar exterior paths at common-spine movie heights. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem lineBox_subset_box {d : ℕ} (B : HalfOpenLatticeBox d) (p q : Site d)
    (hp : p ∈ B.cells) (hq : q ∈ B.cells) : (lineBox p q).finsetCells ⊆ B.finsetCells := by
  intro u hu
  rw [HalfOpenLatticeBox.mem_finsetCells_iff] at hu ⊢
  intro j
  have hj := hu j
  change min (p j) (q j) ≤ u j ∧ u j < max (p j) (q j) + 1 at hj
  have hlo := le_min (hp j).1 (hq j).1
  have hhi := max_lt (hp j).2 (hq j).2
  exact ⟨hlo.trans hj.1, by omega⟩

namespace PrivateColumnComb



theorem planar_lower_ray_free {κ : Type} [Fintype κ] (a : ℕ) (ha : 0 < a)
    (q : κ → Site 2) (left right s : ℤ) (p u : Site 2)
    (hp : p ∉ planarCells a q left right s) (hBelow : p 1 < s)
    (hx : u 0 = p 0) (hy : u 1 ≤ p 1) : u ∉ planarCells a q left right s := by
  classical
  intro hu
  apply hp
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    have hb := ((CombPlacement.branch a (q i 0) (q i 1) s).mem_finsetCells_iff _).mp hi
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩)
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · simpa only [hx] using hb 0
    · have hl := (hb 1).1
      change min (q i 1) s ≤ u 1 at hl
      change min (q i 1) s ≤ p 1 ∧ p 1 < max (q i 1) s + (a : ℤ)
      have hm := le_max_right (q i 1) s
      have ha' := Int.natCast_pos.mpr ha
      exact ⟨hl.trans hy, by omega⟩
  · have hh := (((spine a left right s).mem_finsetCells_iff _).mp hu) 1
    change s ≤ u 1 ∧ _ at hh
    omega

theorem planar_upper_ray_free {κ : Type} [Fintype κ] (a : ℕ)
    (q : κ → Site 2) (left right s : ℤ) (p u : Site 2)
    (hp : p ∉ planarCells a q left right s) (hAbove : s + (a : ℤ) ≤ p 1)
    (hx : u 0 = p 0) (hy : p 1 ≤ u 1) : u ∉ planarCells a q left right s := by
  classical
  intro hu
  apply hp
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    have hb := ((CombPlacement.branch a (q i 0) (q i 1) s).mem_finsetCells_iff _).mp hi
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩)
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · simpa only [hx] using hb 0
    · have hh := (hb 1).2
      change u 1 < max (q i 1) s + (a : ℤ) at hh
      change min (q i 1) s ≤ p 1 ∧ p 1 < max (q i 1) s + (a : ℤ)
      have hm := min_le_right (q i 1) s
      have ha' := Int.natCast_nonneg a
      exact ⟨by omega, hy.trans_lt hh⟩
  · have hh := (((spine a left right s).mem_finsetCells_iff _).mp hu) 1
    change _ ∧ u 1 < s + (a : ℤ) at hh
    omega

theorem planar_outside_x_free {κ : Type} [Fintype κ] (a : ℕ)
    (q : κ → Site 2) (left right s : ℤ)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (u : Site 2) (hx : u 0 < left ∨ right ≤ u 0) : u ∉ planarCells a q left right s := by
  classical
  intro hu
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    have hh := (((CombPlacement.branch a (q i 0) (q i 1) s).mem_finsetCells_iff _).mp hi) 0
    change q i 0 ≤ u 0 ∧ u 0 < q i 0 + (a : ℤ) at hh
    have hs := hSpan i
    rcases hx with hx | hx <;> omega
  · have hh := (((spine a left right s).mem_finsetCells_iff _).mp hu) 0
    change left ≤ u 0 ∧ u 0 < right at hh
    rcases hx with hx | hx <;> omega

theorem planar_boundary_free {κ : Type} [Fintype κ] (a : ℕ)
    (q : κ → Site 2) (left right s : ℤ) (B : HalfOpenLatticeBox 2)
    (hQ : ∀ i, B.lower 1 < q i 1 ∧ q i 1 + (a : ℤ) < B.upper 1)
    (hS : B.lower 1 < s ∧ s + (a : ℤ) < B.upper 1)
    (p : Site 2) (hp : p 1 = B.lower 1 ∨ p 1 = B.upper 1 - 1) :
    p ∉ planarCells a q left right s := by
  classical
  intro hu
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    have hh := (((CombPlacement.branch a (q i 0) (q i 1) s).mem_finsetCells_iff _).mp hi) 1
    change min (q i 1) s ≤ p 1 ∧ p 1 < max (q i 1) s + (a : ℤ) at hh
    have hlo := lt_min (hQ i).1 hS.1
    have hhi : max (q i 1) s + (a : ℤ) < B.upper 1 := by
      rw [← max_add_add_right]
      exact max_lt (hQ i).2 hS.2
    rcases hp with hp | hp <;> omega
  · have hh := (((spine a left right s).mem_finsetCells_iff _).mp hu) 1
    change s ≤ p 1 ∧ p 1 < s + (a : ℤ) at hh
    rcases hp with hp | hp <;> omega

/-- The common-spine slice has connected exterior by literal vertical
rays and the three free outer boundary sides. No planar-tree assertion
is assumed, and no coordinate separation between different branches is
needed for this conclusion. -/
theorem planar_exterior_connected_p2mProof_899a28d8412e {κ : Type} [Fintype κ] (a : ℕ) (ha : 0 < a)
    (q : κ → Site 2) (left right s : ℤ) (B : HalfOpenLatticeBox 2)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (hQ : ∀ i, B.lower 1 < q i 1 ∧ q i 1 + (a : ℤ) < B.upper 1)
    (hS : B.lower 1 < s ∧ s + (a : ℤ) < B.upper 1) :
    ∀ p ∈ B.finsetCells \ planarCells a q left right s, ∀ r ∈ B.finsetCells \ planarCells a q left right s,
      Relation.ReflTransGen (RegionUnitAdjacent (B.finsetCells \ planarCells a q left right s)) p r := by
  classical
  let U := B.finsetCells \ planarCells a q left right s
  have hPos : B.lower 1 < B.upper 1 := by have hh := Int.natCast_nonneg a; omega
  have pathLine (p r : Site 2) (hp : p ∈ B.cells) (hr : r ∈ B.cells)
      (hSafe : ∀ u ∈ (lineBox p r).finsetCells, u ∉ planarCells a q left right s) :
      Relation.ReflTransGen (RegionUnitAdjacent U) p r := by
    apply line_path
    intro u hu
    exact Finset.mem_sdiff.mpr ⟨lineBox_subset_box B p r hp hr hu, hSafe u hu⟩
  have corner (p : Site 2) (hp : p ∈ U) :
      Relation.ReflTransGen (RegionUnitAdjacent U) p ![B.lower 0, B.lower 1] := by
    have hpB := (B.mem_finsetCells_iff _).mp (Finset.mem_sdiff.mp hp).1
    have hpFree := (Finset.mem_sdiff.mp hp).2
    let high : Prop := s + (a : ℤ) ≤ p 1
    let edge : ℤ := if high then B.upper 1 - 1 else B.lower 1
    let e : Site 2 := ![p 0, edge]
    let c : Site 2 := ![B.lower 0, edge]
    have hEdge : edge = B.lower 1 ∨ edge = B.upper 1 - 1 := by
      by_cases h : high <;> simp [edge, h]
    have heB : e ∈ B.cells := by
      intro j
      fin_cases j
      · exact hpB 0
      · change B.lower 1 ≤ edge ∧ edge < B.upper 1
        rcases hEdge with h | h <;> rw [h] <;> omega
    have hcB : c ∈ B.cells := by
      intro j
      fin_cases j
      · exact ⟨le_rfl, (hpB 0).1.trans_lt (hpB 0).2⟩
      · exact heB 1
    have hBottom : ![B.lower 0, B.lower 1] ∈ B.cells := by
      intro j
      fin_cases j
      · exact hcB 0
      · exact ⟨le_rfl, hPos⟩
    have pToEdge : Relation.ReflTransGen (RegionUnitAdjacent U) p e := by
      apply pathLine p e hpB heB
      intro u hu
      have hh := ((lineBox p e).mem_finsetCells_iff _).mp hu
      have hx : u 0 = p 0 := by
        have h := hh 0
        change min (p 0) (p 0) ≤ u 0 ∧ u 0 < max (p 0) (p 0) + 1 at h
        rw [min_self, max_self] at h
        omega
      by_cases hHigh : high
      · have hPa : s + (a : ℤ) ≤ p 1 := hHigh
        have hEdgeEq : edge = B.upper 1 - 1 := if_pos hHigh
        have hy : p 1 ≤ u 1 := by
          have h := hh 1
          change min (p 1) edge ≤ u 1 ∧ _ at h
          rw [hEdgeEq, min_eq_left (by have hp1 := hpB 1; omega)] at h
          exact h.1
        exact planar_upper_ray_free a q left right s p u hpFree hPa hx hy
      · have hPa : p 1 < s + (a : ℤ) := by change ¬s + (a : ℤ) ≤ p 1 at hHigh; omega
        by_cases hBelow : p 1 < s
        · have hEdgeEq : edge = B.lower 1 := if_neg hHigh
          have hy : u 1 ≤ p 1 := by
            have h := hh 1
            change _ ∧ u 1 < max (p 1) edge + 1 at h
            rw [hEdgeEq, max_eq_left (hpB 1).1] at h
            omega
          exact planar_lower_ray_free a ha q left right s p u hpFree hBelow hx hy
        · have hpX : p 0 < left ∨ right ≤ p 0 := by
            by_contra! hn
            apply hpFree
            apply Finset.mem_union_right
            rw [HalfOpenLatticeBox.mem_finsetCells_iff]
            intro j
            fin_cases j
            · exact ⟨hn.1, hn.2⟩
            · change s ≤ p 1 ∧ p 1 < s + (a : ℤ)
              exact ⟨by omega, hPa⟩
          exact planar_outside_x_free a q left right s hSpan u (hx ▸ hpX)
    have edgeToCorner : Relation.ReflTransGen (RegionUnitAdjacent U) e c := by
      apply pathLine e c heB hcB
      intro u hu
      have hh := (((lineBox e c).mem_finsetCells_iff _).mp hu) 1
      change min edge edge ≤ u 1 ∧ u 1 < max edge edge + 1 at hh
      rw [min_self, max_self] at hh
      have heq : u 1 = edge := by omega
      exact planar_boundary_free a q left right s B hQ hS u (heq ▸ hEdge)
    have downCorner : Relation.ReflTransGen (RegionUnitAdjacent U) c ![B.lower 0, B.lower 1] := by
      apply pathLine c _ hcB hBottom
      intro u hu
      have hh := (((lineBox c ![B.lower 0, B.lower 1]).mem_finsetCells_iff _).mp hu) 0
      change min (B.lower 0) (B.lower 0) ≤ u 0 ∧ u 0 < max (B.lower 0) (B.lower 0) + 1 at hh
      rw [min_self, max_self] at hh
      have heq : u 0 = B.lower 0 := by omega
      exact planar_outside_x_free a q left right s hSpan u (Or.inl (heq ▸ hLeft))
    exact (pToEdge.trans edgeToCorner).trans downCorner
  intro p hp r hr
  exact (corner p hp).trans (Relation.ReflTransGen.symmetric (RegionUnitAdjacent.symm U) (corner r hr))

end PrivateColumnComb
end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.PrivateColumnComb.planar_exterior_connected_p2mProof_899a28d8412e := @ContinuousRectangleTilings.PrivateColumnComb.planar_exterior_connected_p2mProof_899a28d8412e
