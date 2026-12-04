-- Prove2me | solution 1 for ContinuousRectangleTilings.TerminalEscapePartition.exists_local_prism_chart_of_live_fat
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:18:53.386808+00:00
-- url     : https://prove2.me/submissions/f036f4a1-1538-4702-8dc0-fa2f02595140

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_a2.hex_76.Def_RectangleTilingsCombPlacement
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Theorems.hex_b4.hex_42.Thm_ContinuousRectangleTilings_TerminalEscapePartition_primitive_disjoint

/-!
# Literal three-piece terminal escapes

A source room and its private column have globally clear transverse
projections against the foreign columns. A bounded search supplies one
clear horizontal bridge. The resulting three boxes share that actual
horizontal band; no unverified planar detour is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes

open SparseDetours















theorem common_band (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    ∀ k, (piece a T q y k).lower 1 ≤ y ∧ y + a ≤ (piece a T q y k).upper 1 := by
  intro k
  fin_cases k
  · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · exact ⟨le_rfl, le_rfl⟩
  · change min (q 1) y ≤ y ∧ y + a ≤ max (q 1) y + a
    have hm := le_max_right (q 1) y
    exact ⟨min_le_right _ _, by omega⟩





























end ContinuousRectangleTilings.TerminalEscapes

end

/-! Actual lattice paths inside the three-box terminal escape. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes







theorem piece_subset_cells (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) (k : Fin 3) :
    (piece a T q y k).finsetCells ⊆ cells a T q y := by
  intro u hu
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hu⟩







end ContinuousRectangleTilings.TerminalEscapes

end

/-!
# A private disjoint chart retaining the literal terminal room

The source and target legs are each split into their original core and
two extensions. The seventh primitive is the actual intervening bridge.
Empty extensions can subsequently be omitted. No remote endpoint plane
is propagated through the terminal room.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapePartition

open TerminalEscapes SparseDetours





theorem verticalPart_cover (left right lower coreLower coreUpper upper : ℤ)
    (hLo : lower ≤ coreLower) (hCore : coreLower ≤ coreUpper) (hHi : coreUpper ≤ upper) :
    Finset.univ.biUnion (fun k => (verticalPart left right lower coreLower coreUpper upper k).finsetCells) =
      (rectangle left right lower upper).finsetCells := by
  ext u
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    have hx := ((verticalPart left right lower coreLower coreUpper upper k).mem_finsetCells_iff u).mp hk 0
    have hy := ((verticalPart left right lower coreLower coreUpper upper k).mem_finsetCells_iff u).mp hk 1
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · fin_cases k <;> exact hx
    · change lower ≤ u 1 ∧ u 1 < upper
      fin_cases k <;> dsimp [verticalPart, rectangle] at hy <;> omega
  · intro h
    have hx := ((rectangle left right lower upper).mem_finsetCells_iff u).mp h 0
    have hy := ((rectangle left right lower upper).mem_finsetCells_iff u).mp h 1
    change lower ≤ u 1 ∧ u 1 < upper at hy
    by_cases hl : u 1 < coreLower
    · refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ?_⟩
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      fin_cases j
      · exact hx
      · change lower ≤ u 1 ∧ u 1 < coreLower
        exact ⟨hy.1, hl⟩
    by_cases hh : u 1 < coreUpper
    · refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ?_⟩
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      fin_cases j
      · exact hx
      · change coreLower ≤ u 1 ∧ u 1 < coreUpper
        exact ⟨by omega, hh⟩
    · refine Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, ?_⟩
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      fin_cases j
      · exact hx
      · change coreUpper ≤ u 1 ∧ u 1 < upper
        exact ⟨by omega, hy.2⟩

















theorem sourcePart_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (y : ℤ) (hT : T.lower 1 ≤ T.upper 1) :
    Finset.univ.biUnion (fun k => (sourcePart a T y k).finsetCells) = (sourceLeg a T y).finsetCells :=
  verticalPart_cover _ _ _ _ _ _ (min_le_left _ _) hT (le_max_left _ _)

theorem targetPart_cover (a : ℕ) (q : Site 2) (y : ℤ) :
    Finset.univ.biUnion (fun k => (targetPart a q y k).finsetCells) =
      (CombPlacement.branch a (q 0) (q 1) y).finsetCells := by
  have he := verticalPart_cover (q 0) (q 0 + a) (min (q 1) y) (q 1) (q 1 + a)
    (max (q 1 + a) (y + a)) (min_le_left _ _) (by omega) (le_max_left _ _)
  have hBox : rectangle (q 0) (q 0 + a) (min (q 1) y) (max (q 1 + a) (y + a)) =
      CombPlacement.branch a (q 0) (q 1) y := by
    apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · exact max_add_add_right _ _ _
  rw [hBox] at he
  exact he




theorem bridge_legs_corridor_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hTX : T.lower 0 ≤ T.upper 0)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    ((sourceLeg a T y).finsetCells ∪ (CombPlacement.branch a (q 0) (q 1) y).finsetCells) ∪
      (corridor a T q y).finsetCells = cells a T q y := by
  have hSource (u : Site 2) (hx : T.lower 0 ≤ u 0 ∧ u 0 < T.upper 0)
      (hy : y ≤ u 1 ∧ u 1 < y + a) : u ∈ (sourceLeg a T y).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · have hb := common_band a T q y 0
      change min (T.lower 1) y ≤ u 1 ∧ u 1 < max (T.upper 1) (y + a)
      exact ⟨hb.1.trans hy.1, hy.2.trans_le hb.2⟩
  have hTarget (u : Site 2) (hx : q 0 ≤ u 0 ∧ u 0 < q 0 + a)
      (hy : y ≤ u 1 ∧ u 1 < y + a) : u ∈ (CombPlacement.branch a (q 0) (q 1) y).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · have hb := common_band a T q y 2
      exact ⟨hb.1.trans hy.1, hy.2.trans_le hb.2⟩
  have hCorr (u : Site 2) (hx : if T.upper 0 ≤ q 0 then T.upper 0 ≤ u 0 ∧ u 0 < q 0
      else q 0 + a ≤ u 0 ∧ u 0 < T.lower 0) (hy : y ≤ u 1 ∧ u 1 < y + a) :
      u ∈ (corridor a T q y).finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    by_cases hb : T.upper 0 ≤ q 0
    · simp only [if_pos hb] at hx
      fin_cases j
      · simpa only [corridor, if_pos hb, rectangle, Matrix.cons_val_zero] using hx
      · simpa only [corridor, if_pos hb, rectangle, Matrix.cons_val_one] using hy
    · simp only [if_neg hb] at hx
      fin_cases j
      · simpa only [corridor, if_neg hb, rectangle, Matrix.cons_val_zero] using hx
      · simpa only [corridor, if_neg hb, rectangle, Matrix.cons_val_one] using hy
  ext u
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact piece_subset_cells a T q y 0 h
      · exact piece_subset_cells a T q y 2 h
    · have hx := (((corridor a T q y).mem_finsetCells_iff u).mp h) 0
      have hy := (((corridor a T q y).mem_finsetCells_iff u).mp h) 1
      refine piece_subset_cells a T q y 1 ?_
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      by_cases hb : T.upper 0 ≤ q 0
      · simp only [corridor, if_pos hb, rectangle, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
        fin_cases j
        · change min (T.lower 0) (q 0) ≤ u 0 ∧ u 0 < max (T.upper 0) (q 0 + a)
          have hl := min_le_left (T.lower 0) (q 0)
          have hh := le_max_right (T.upper 0) (q 0 + a)
          omega
        · exact hy
      · simp only [corridor, if_neg hb, rectangle, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
        fin_cases j
        · change min (T.lower 0) (q 0) ≤ u 0 ∧ u 0 < max (T.upper 0) (q 0 + a)
          have hl := min_le_right (T.lower 0) (q 0)
          have hh := le_max_left (T.upper 0) (q 0 + a)
          omega
        · exact hy
  · intro hu
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
    fin_cases k
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hk)
    · have hx := (((piece a T q y 1).mem_finsetCells_iff u).mp hk) 0
      have hy := (((piece a T q y 1).mem_finsetCells_iff u).mp hk) 1
      change min (T.lower 0) (q 0) ≤ u 0 ∧ u 0 < max (T.upper 0) (q 0 + a) at hx
      change y ≤ u 1 ∧ u 1 < y + a at hy
      by_cases hb : T.upper 0 ≤ q 0
      · rw [min_eq_left (hTX.trans hb), max_eq_right (by omega)] at hx
        by_cases hs : u 0 < T.upper 0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hSource u ⟨hx.1, hs⟩ hy))
        by_cases hc : u 0 < q 0
        · exact Finset.mem_union_right _ (hCorr u (by simpa only [if_pos hb] using (show T.upper 0 ≤ u 0 ∧ u 0 < q 0 by omega)) hy)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hTarget u ⟨by omega, hx.2⟩ hy))
      · have hr : q 0 + (a : ℤ) ≤ T.lower 0 := hX.resolve_left hb
        rw [min_eq_right (by omega), max_eq_left (hr.trans hTX)] at hx
        by_cases hs : u 0 < q 0 + a
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hTarget u ⟨hx.1, hs⟩ hy))
        by_cases hc : u 0 < T.lower 0
        · exact Finset.mem_union_right _ (hCorr u (by simpa only [if_neg hb] using (show q 0 + a ≤ u 0 ∧ u 0 < T.lower 0 by omega)) hy)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hSource u ⟨by omega, hx.2⟩ hy))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hk)

theorem primitive_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    Finset.univ.biUnion (fun i => (primitive a T q y i).finsetCells) = cells a T q y := by
  have hSource (u : Site 2) : (∃ k, u ∈ (sourcePart a T y k).finsetCells) ↔ u ∈ (sourceLeg a T y).finsetCells := by
    rw [← sourcePart_cover a T y (hT 1)]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  have hTarget (u : Site 2) : (∃ k, u ∈ (targetPart a q y k).finsetCells) ↔
      u ∈ (CombPlacement.branch a (q 0) (q 1) y).finsetCells := by
    rw [← targetPart_cover a q y]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [← bridge_legs_corridor_cover a T q y (hT 0) hX]
  ext u
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    cases i with
    | inl i => exact Finset.mem_union_left _ (Finset.mem_union_left _ ((hSource u).mp ⟨i, hi⟩))
    | inr i =>
      cases i with
      | inl i => exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hTarget u).mp ⟨i, hi⟩))
      | inr i => exact Finset.mem_union_right _ hi
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, hi⟩ := (hSource u).mpr h
        exact Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, hi⟩
      · obtain ⟨i, hi⟩ := (hTarget u).mpr h
        exact Finset.mem_biUnion.mpr ⟨.inr (.inl i), Finset.mem_univ _, hi⟩
    · exact Finset.mem_biUnion.mpr ⟨.inr (.inr ()), Finset.mem_univ _, h⟩









theorem live_card_le (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) : (live a T q y).card ≤ 7 := by
  have hh := Finset.card_le_univ (live a T q y)
  simpa only [Index, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] using hh

theorem live_cover (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    (live a T q y).biUnion (fun i => (primitive a T q y i).finsetCells) = cells a T q y := by
  rw [← primitive_cover a T q y hT hX]
  ext u
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    refine Finset.mem_biUnion.mpr ⟨i, (mem_live _ _ _ _ _).mpr ?_, hi⟩
    intro j
    have hh := (((primitive a T q y i).mem_finsetCells_iff u).mp hi) j
    exact hh.1.trans_lt hh.2



end ContinuousRectangleTilings.TerminalEscapePartition

end

/-! Fat local contacts retain whole clipped source cells. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapePartition

open TerminalEscapes SparseDetours

theorem tailPrism_fat_contact (a : ℕ) (A B : HalfOpenLatticeBox 2)
    (start : ℤ) (height : ℕ) (hHeight : a ≤ height) (axis : Fin 2)
    (hFace : A.upper axis = B.lower axis ∨ B.upper axis = A.lower axis)
    (hWidth : ∀ j ≠ axis, (a : ℤ) ≤ min (A.upper j) (B.upper j) - max (A.lower j) (B.lower j)) :
    FatRectangularFaceAdjacent a (tailPrismBox start height A) (tailPrismBox start height B) := by
  refine ⟨axis.succ, hFace, ?_⟩
  intro j hj
  refine Fin.cases ?_ (fun k hk => ?_) j hj
  · intro _
    change (a : ℤ) ≤ min (start + (height : ℤ)) (start + height) - max start start
    simpa only [min_self, max_self, add_sub_cancel_left] using Int.ofNat_le.mpr hHeight
  · exact hWidth k (fun he => hk (congrArg Fin.succ he))

theorem verticalPart_core_contact (a : ℕ) (left right lower coreLower coreUpper upper start : ℤ)
    (height : ℕ) (hHeight : a ≤ height) (hWidth : (a : ℤ) ≤ right - left) (k : Fin 3)
    (hk : k ≠ 0) :
    FatRectangularFaceAdjacent a
      (tailPrismBox start height (verticalPart left right lower coreLower coreUpper upper k))
      (tailPrismBox start height (verticalPart left right lower coreLower coreUpper upper 0)) := by
  apply tailPrism_fat_contact a _ _ start height hHeight 1
  · fin_cases k
    · exact (hk rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro j hj
    fin_cases j
    · fin_cases k <;>
        change (a : ℤ) ≤ min right right - max left left <;>
        simpa only [min_self, max_self] using hWidth
    · exact (hj rfl).elim

/-- If both possible extensions have fat positive lengths, a mesh-wide
band never cuts partially across the retained core. -/
theorem band_position_of_fat_extensions (a : ℕ) (lower upper y : ℤ)
    (hCore : (a : ℤ) ≤ upper - lower)
    (hLower : y < lower → (a : ℤ) ≤ lower - y)
    (hUpper : upper < y + (a : ℤ) → (a : ℤ) ≤ y + a - upper) :
    y + (a : ℤ) ≤ lower ∨ (lower ≤ y ∧ y + (a : ℤ) ≤ upper) ∨ upper ≤ y := by
  by_cases hl : y + (a : ℤ) ≤ lower
  · exact Or.inl hl
  by_cases hu : upper ≤ y
  · exact Or.inr (Or.inr hu)
  exact Or.inr (Or.inl ⟨by
    by_contra! h
    have hh := hLower h
    omega, by
    by_contra! h
    have hh := hUpper h
    omega⟩)

theorem band_inside_verticalPart (a : ℕ) (left right lower upper y : ℤ)
    (hPosition : y + (a : ℤ) ≤ lower ∨ (lower ≤ y ∧ y + (a : ℤ) ≤ upper) ∨ upper ≤ y) :
    ∃ k : Fin 3,
      (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).lower 1 ≤ y ∧
      y + (a : ℤ) ≤ (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).upper 1 := by
  rcases hPosition with hl | h | hu
  · refine ⟨1, ?_, hl⟩
    change min lower y ≤ y
    exact min_le_right _ _
  · exact ⟨0, h⟩
  · refine ⟨2, hu, ?_⟩
    change y + (a : ℤ) ≤ max upper (y + a)
    exact le_max_right _ _

theorem exists_live_bandPart (a : ℕ) (ha : 0 < a) (left right lower upper y : ℤ)
    (hWidth : left < right) (hCore : (a : ℤ) ≤ upper - lower)
    (hFat : ∀ k : Fin 3,
      (∀ j, (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).lower j <
        (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).upper j) →
      (a : ℤ) ≤ (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).upper 1 -
        (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).lower 1) :
    ∃ k : Fin 3,
      (∀ j, (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).lower j <
        (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).upper j) ∧
      (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).lower 1 ≤ y ∧
      y + (a : ℤ) ≤ (verticalPart left right (min lower y) lower upper (max upper (y + a)) k).upper 1 := by
  have hp : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hLower (h : y < lower) : (a : ℤ) ≤ lower - y := by
    have hh := hFat 1 (by
      intro j
      fin_cases j
      · exact hWidth
      · change min lower y < lower
        simpa only [min_eq_right h.le] using h)
    change (a : ℤ) ≤ lower - min lower y at hh
    simpa only [min_eq_right h.le] using hh
  have hUpper (h : upper < y + (a : ℤ)) : (a : ℤ) ≤ y + a - upper := by
    have hh := hFat 2 (by
      intro j
      fin_cases j
      · exact hWidth
      · change upper < max upper (y + (a : ℤ))
        simpa only [max_eq_right h.le] using h)
    change (a : ℤ) ≤ max upper (y + (a : ℤ)) - upper at hh
    simpa only [max_eq_right h.le] using hh
  obtain ⟨k, hl, hu⟩ := band_inside_verticalPart a left right lower upper y
    (band_position_of_fat_extensions a lower upper y hCore hLower hUpper)
  refine ⟨k, ?_, hl, hu⟩
  intro j
  fin_cases j
  · fin_cases k <;> exact hWidth
  · exact lt_of_le_of_lt hl (lt_of_lt_of_le (by omega : y < y + (a : ℤ)) hu)

theorem bandPart_corridor_contact (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y start : ℤ)
    (height : ℕ) (hHeight : a ≤ height) (hTX : T.lower 0 ≤ T.upper 0)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0)
    (k : Fin 3) (hl : (sourcePart a T y k).lower 1 ≤ y)
    (hu : y + (a : ℤ) ≤ (sourcePart a T y k).upper 1) :
    FatRectangularFaceAdjacent a (tailPrismBox start height (sourcePart a T y k))
      (tailPrismBox start height (corridor a T q y)) := by
  apply tailPrism_fat_contact a _ _ start height hHeight 0
  · by_cases h : T.upper 0 ≤ q 0
    · left
      fin_cases k <;> simp [sourcePart, verticalPart, corridor, h, rectangle]
    · right
      fin_cases k <;> simp [sourcePart, verticalPart, corridor, h, rectangle]
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · change (a : ℤ) ≤ min ((sourcePart a T y k).upper 1) ((corridor a T q y).upper 1) -
        max ((sourcePart a T y k).lower 1) ((corridor a T q y).lower 1)
      have hc : (corridor a T q y).lower 1 = y ∧ (corridor a T q y).upper 1 = y + (a : ℤ) := by
        by_cases h : T.upper 0 ≤ q 0 <;> simp [corridor, h, rectangle]
      rw [hc.1, hc.2, min_eq_right hu, max_eq_right hl]
      omega

theorem corridor_bandPart_contact (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y start : ℤ)
    (height : ℕ) (hHeight : a ≤ height) (hTX : T.lower 0 ≤ T.upper 0)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0)
    (k : Fin 3) (hl : (targetPart a q y k).lower 1 ≤ y)
    (hu : y + (a : ℤ) ≤ (targetPart a q y k).upper 1) :
    FatRectangularFaceAdjacent a (tailPrismBox start height (corridor a T q y))
      (tailPrismBox start height (targetPart a q y k)) := by
  apply fatRectangularFaceAdjacent_symm
  apply tailPrism_fat_contact a _ _ start height hHeight 0
  · by_cases h : T.upper 0 ≤ q 0
    · right
      fin_cases k <;> simp [targetPart, verticalPart, corridor, h, rectangle]
    · left
      fin_cases k <;> simp [targetPart, verticalPart, corridor, h, rectangle]
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · have hc : (corridor a T q y).lower 1 = y ∧ (corridor a T q y).upper 1 = y + (a : ℤ) := by
        by_cases h : T.upper 0 ≤ q 0 <;> simp [corridor, h, rectangle]
      change (a : ℤ) ≤ min ((targetPart a q y k).upper 1) ((corridor a T q y).upper 1) -
        max ((targetPart a q y k).lower 1) ((corridor a T q y).lower 1)
      rw [hc.1, hc.2, min_eq_right hu, max_eq_right hl]
      omega

/-- A real seven-piece fat chart needs only fatness of its live pieces.
The normal height and the clipped source widths may have arbitrary residues. -/
theorem exists_local_prism_chart_of_live_fat_p2mProof_1fb5543d211d (a : ℕ) (ha : 0 < a)
    (T : HalfOpenLatticeBox 2) (q : Site 2) (y start : ℤ) (height : ℕ)
    (hHeight : a ≤ height) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hX : T.upper 0 + (a : ℤ) ≤ q 0 ∨ q 0 + (a : ℤ) + a ≤ T.lower 0)
    (hLiveFat : ∀ i ∈ live a T q y, ∀ j,
      (a : ℤ) ≤ (primitive a T q y i).upper j - (primitive a T q y i).lower j) :
    ∃ (n : ℕ) (cell : Fin n → HalfOpenLatticeBox 3)
      (adj : Fin n → Fin n → Prop) (source target : Fin n),
      n ≤ 7 ∧ cell source = tailPrismBox start height T ∧
      cell target = tailPrismBox start height (square a q) ∧
      Finset.univ.biUnion (fun v => (cell v).finsetCells) = tailPrismCells start height (cells a T q y) ∧
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) ∧
      (∀ v j, (a : ℤ) ≤ (cell v).upper j - (cell v).lower j) ∧
      Symmetric adj ∧ (∀ v, Relation.ReflTransGen adj source v) ∧
      (∀ u v, adj u v → FatRectangularFaceAdjacent a (cell u) (cell v)) ∧
      ∀ D : ℕ, D ≤ a → ∀ u v, adj u v →
        ∃ F : OrientedFatFaceFrame cell D u v, ∀ j ≠ F.frame.axis,
          (a : ℤ) - 2 * (D : ℤ) ≤ F.frame.box.upper j - F.frame.box.lower j := by
  classical
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hOrdered (j : Fin 2) : T.lower j ≤ T.upper j := by have hh := hFat j; omega
  have hX0 : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0 := by
    rcases hX with hh | hh <;> omega
  let L := live a T q y
  let C (v : ↥L) := tailPrismBox start height (primitive a T q y v.val)
  have hWidth (v : ↥L) (j : Fin 3) : (a : ℤ) ≤ (C v).upper j - (C v).lower j := by
    refine Fin.cases ?_ (fun j => hLiveFat v.val v.property j) j
    change (a : ℤ) ≤ start + (height : ℤ) - start
    have hh := Int.ofNat_le.mpr hHeight
    omega
  have hs : (.inl 0 : Index) ∈ L := by
    apply (mem_live _ _ _ _ _).mpr
    intro j
    rw [primitive_source]
    have hh := hFat j
    omega
  have ht : (.inr (.inl 0) : Index) ∈ L := by
    apply (mem_live _ _ _ _ _).mpr
    intro j
    rw [primitive_target]
    change q j < q j + (a : ℤ)
    omega
  have hc : (.inr (.inr ()) : Index) ∈ L := by
    apply (mem_live _ _ _ _ _).mpr
    intro j
    fin_cases j
    · change (corridor a T q y).lower 0 < (corridor a T q y).upper 0
      have hh := hFat 0
      by_cases hx : T.upper 0 ≤ q 0
      · simp only [corridor, if_pos hx, rectangle, Matrix.cons_val_zero]
        rcases hX with hX | hX <;> omega
      · simp only [corridor, if_neg hx, rectangle, Matrix.cons_val_zero]
        rcases hX with hX | hX <;> omega
    · change (corridor a T q y).lower 1 < (corridor a T q y).upper 1
      by_cases hx : T.upper 0 ≤ q 0 <;> simp [corridor, hx, rectangle, ha]
  let s : ↥L := ⟨.inl 0, hs⟩
  let t : ↥L := ⟨.inr (.inl 0), ht⟩
  let c : ↥L := ⟨.inr (.inr ()), hc⟩
  let rel := fun u v : ↥L => FatRectangularFaceAdjacent a (C u) (C v)
  have hSourcePath (k : Fin 3) (hk : (.inl k : Index) ∈ L) :
      Relation.ReflTransGen rel s ⟨.inl k, hk⟩ := by
    by_cases he : k = 0
    · subst k
      exact .refl
    · apply Relation.ReflTransGen.single
      apply fatRectangularFaceAdjacent_symm
      exact verticalPart_core_contact a (T.lower 0) (T.upper 0) (min (T.lower 1) y)
        (T.lower 1) (T.upper 1) (max (T.upper 1) (y + a)) start height hHeight (hFat 0) k he
  have hTargetPath (k : Fin 3) (hk : (.inr (.inl k) : Index) ∈ L) :
      Relation.ReflTransGen rel t ⟨.inr (.inl k), hk⟩ := by
    by_cases he : k = 0
    · subst k
      exact .refl
    · apply Relation.ReflTransGen.single
      apply fatRectangularFaceAdjacent_symm
      exact verticalPart_core_contact a (q 0) (q 0 + a) (min (q 1) y) (q 1) (q 1 + a)
        (max (q 1 + a) (y + a)) start height hHeight (by omega) k he
  obtain ⟨ks, hks, hksL, hksU⟩ := exists_live_bandPart a ha (T.lower 0) (T.upper 0)
    (T.lower 1) (T.upper 1) y (by have hh := hFat 0; omega) (hFat 1)
    (fun k hk => hLiveFat (.inl k) ((mem_live _ _ _ _ _).mpr hk) 1)
  have hksMem : (.inl ks : Index) ∈ L := (mem_live _ _ _ _ _).mpr hks
  have hSC : Relation.ReflTransGen rel s c := (hSourcePath ks hksMem).tail
    (bandPart_corridor_contact a T q y start height hHeight (hOrdered 0) hX0 ks hksL hksU)
  obtain ⟨kt, hkt, hktL, hktU⟩ := exists_live_bandPart a ha (q 0) (q 0 + a)
    (q 1) (q 1 + a) y (by omega) (by omega)
    (fun k hk => hLiveFat (.inr (.inl k)) ((mem_live _ _ _ _ _).mpr hk) 1)
  have hktMem : (.inr (.inl kt) : Index) ∈ L := (mem_live _ _ _ _ _).mpr hkt
  have hCT : rel c ⟨.inr (.inl kt), hktMem⟩ :=
    corridor_bandPart_contact a T q y start height hHeight (hOrdered 0) hX0 kt hktL hktU
  have hRev : Relation.ReflTransGen rel ⟨.inr (.inl kt), hktMem⟩ t :=
    Relation.ReflTransGen.symmetric (fun _ _ h => fatRectangularFaceAdjacent_symm a h) (hTargetPath kt hktMem)
  have hST : Relation.ReflTransGen rel s t := (hSC.tail hCT).trans hRev
  have hConnected (v : ↥L) : Relation.ReflTransGen rel s v := by
    obtain ⟨v, hv⟩ := v
    cases v with
    | inl k => exact hSourcePath k hv
    | inr v =>
      cases v with
      | inl k => exact hST.trans (hTargetPath k hv)
      | inr v => cases v; exact hSC
  have hDisj : Pairwise fun v w : ↥L => Disjoint (C v).finsetCells (C w).finsetCells := by
    intro v w hvw
    apply Finset.disjoint_left.mpr
    intro z hzv hzw
    rw [← tailPrismCells_box] at hzv hzw
    exact Finset.disjoint_left.mp (primitive_disjoint a T q y (hOrdered 1) hX0
      (fun he => hvw (Subtype.ext he)))
      ((mem_tailPrismCells _ _ _ z).mp hzv).2.2 ((mem_tailPrismCells _ _ _ z).mp hzw).2.2
  have hCover : Finset.univ.biUnion (fun v : ↥L => (C v).finsetCells) =
      tailPrismCells start height (cells a T q y) := by
    rw [← live_cover a T q y hOrdered hX0]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, ← tailPrismCells_box, mem_tailPrismCells]
    constructor
    · rintro ⟨v, hl, hu, hp⟩
      exact ⟨hl, hu, v.val, v.property, hp⟩
    · rintro ⟨hl, hu, v, hv, hp⟩
      exact ⟨⟨v, hv⟩, hl, hu, hp⟩
  let e : Fin L.card ≃ ↥L := L.equivFin.symm
  let cell (v : Fin L.card) := C (e v)
  let adj := fun u v : Fin L.card => FatRectangularFaceAdjacent a (cell u) (cell v)
  refine ⟨L.card, cell, adj, e.symm s, e.symm t, live_card_le a T q y, ?_, ?_, ?_, ?_,
    (fun v j => hWidth (e v) j), (fun _ _ h => fatRectangularFaceAdjacent_symm a h), ?_, (fun _ _ h => h), ?_⟩
  · simp only [cell, Equiv.apply_symm_apply, C, s, primitive_source]
  · simp only [cell, Equiv.apply_symm_apply, C, t, primitive_target]
  · rw [← hCover]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨e v, hv⟩, fun ⟨v, hv⟩ => ⟨e.symm v, by
      simpa only [cell, Equiv.apply_symm_apply] using hv⟩⟩
  · intro v w hvw
    apply Set.disjoint_left.mpr
    intro z hzv hzw
    exact Finset.disjoint_left.mp (hDisj (fun he => hvw (e.injective he)))
      (((cell v).mem_finsetCells_iff z).mpr hzv) (((cell w).mem_finsetCells_iff z).mpr hzw)
  · intro v
    have hp : Relation.ReflTransGen adj (e.symm s) (e.symm (e v)) := Relation.ReflTransGen.lift e.symm
      (fun _ _ h => by simpa only [adj, cell, Equiv.apply_symm_apply] using h) (hConnected (e v))
    simpa only [Equiv.symm_apply_apply] using hp
  · intro D hD u v huv
    have hd := Int.ofNat_le.mpr hD
    exact exists_orientedFatFaceFrame_of_contact cell D a huv
      (fun j => ⟨hd.trans (hWidth (e u) j), hd.trans (hWidth (e v) j)⟩)

end ContinuousRectangleTilings.TerminalEscapePartition

end

theorem solution : type_of% @ContinuousRectangleTilings.TerminalEscapePartition.exists_local_prism_chart_of_live_fat_p2mProof_1fb5543d211d := @ContinuousRectangleTilings.TerminalEscapePartition.exists_local_prism_chart_of_live_fat_p2mProof_1fb5543d211d
