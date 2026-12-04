-- Prove2me | solution 1 for ContinuousRectangleTilings.PrivateWrapper.SelectedPlacement.arena_slice_inside_base
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:13:45.979068+00:00
-- url     : https://prove2.me/submissions/1f2f372d-e567-4989-b8a7-1fdfa55b351c

import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_fd.hex_27.Def_RectangleTilingsPrivateColumnExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_29.hex_0e.Def_RectangleTilingsPrivateColumnDeparture
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_bc.hex_ab.Def_RectangleTilingsPrivateCollectorInventories
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_0a.hex_2c.Def_RectangleTilingsLatticeShellConnectivity
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_6c.hex_b6.Def_RectangleTilingsPrismConnectivity
import Definitions.hex_3b.hex_b0.Def_RectangleTilingsMarkedNativeEscapes
import Definitions.hex_a2.hex_76.Def_RectangleTilingsCombPlacement
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement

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

/-!
# A disjoint common comb for actual long private columns

The common spine avoids every private footprint in its y coordinate.
Each straight branch excludes both the footprint and the spine band.
Thus the whole spine is retained as one box, with no cut through a room.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.PrivateColumnComb

open SparseDetours TerminalEscapes TerminalEscapePartition















theorem stem_xbounds (a : ℕ) (q : Site 2) (s : ℤ) (u : Site 2)
    (hu : u ∈ (stem a q s).finsetCells) : q 0 ≤ u 0 ∧ u 0 < q 0 + a := by
  have hh := (((stem a q s).mem_finsetCells_iff u).mp hu) 0
  by_cases h : q 1 + a ≤ s <;> simpa only [stem, h, if_true, if_false, rectangle, Matrix.cons_val_zero] using hh



























end ContinuousRectangleTilings.PrivateColumnComb

end

/-!
# The disjoint collective physical wrapper

Local escapes retain their terminal cells and omit their private Q cell.
The omitted cell is contained in the actual long normal column. One whole
common spine and its straight branches join all those columns.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes TerminalEscapePartition SparseDetours









theorem columnHeight_cast {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (i : κ) :
    (columnHeight start height level length i : ℤ) =
      columnFinish start height level length i - columnStart start level i := by
  apply Int.toNat_of_nonneg
  have hLow := min_le_left (start i) level
  have hHigh := le_max_left (start i + height i) (level + length)
  dsimp [columnFinish, columnStart]
  omega

theorem column_contains_native {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (i : κ) :
    columnStart start level i ≤ start i ∧ start i + (height i : ℤ) ≤
      columnStart start level i + columnHeight start height level length i := by
  rw [columnHeight_cast]
  exact ⟨min_le_left _ _, by have hh := le_max_left (start i + height i) (level + length); dsimp [columnFinish]; omega⟩



















theorem local_cell_subset {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (p : LocalSlot a T q y) :
    (cell a T q y start height level length left right s (.inl p)).finsetCells ⊆ localArena a T q y start height p.1 := by
  intro z hz
  change z ∈ (tailPrismBox (start p.1) (height p.1) (primitive a (T p.1) (q p.1) (y p.1) p.2.val)).finsetCells at hz
  rw [← tailPrismCells_box] at hz
  obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ z).mp hz
  apply (mem_tailPrismCells _ _ _ z).mpr
  refine ⟨hl, hu, ?_⟩
  rw [← primitive_cover a (T p.1) (q p.1) (y p.1) (hOrdered p.1) (hX p.1)]
  exact Finset.mem_biUnion.mpr ⟨p.2.val, Finset.mem_univ _, hp⟩

theorem native_q_subset_column {κ : Type} (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (i : κ) :
    (tailPrismBox (start i) (height i) (square a (q i))).finsetCells ⊆
      (coreCell a q start height level length left right s (.inl i)).finsetCells := by
  intro z hz
  rw [← tailPrismCells_box] at hz
  obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ z).mp hz
  change z ∈ (tailPrismBox (columnStart start level i) (columnHeight start height level length i) (square a (q i))).finsetCells
  rw [← tailPrismCells_box]
  apply (mem_tailPrismCells _ _ _ z).mpr
  have hh := column_contains_native start height level length i
  exact ⟨hh.1.trans hl, hu.trans_le hh.2, hp⟩

theorem core_subset_arena {κ : Type} [Fintype κ] (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ) :
    coreArena a q start height level length left right s ⊆ arena a T q y start height level length left right s := by
  intro z hz
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_biUnion.mpr ⟨.inr i, Finset.mem_univ _, hi⟩

theorem local_subset_arena {κ : Type} [Fintype κ] (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0) (i : κ) :
    localArena a T q y start height i ⊆ arena a T q y start height level length left right s := by
  classical
  intro z hz
  obtain ⟨hl, hu, hp⟩ := (mem_tailPrismCells _ _ _ z).mp hz
  rw [← live_cover a (T i) (q i) (y i) (hOrdered i) (hX i)] at hp
  obtain ⟨p, hpL, hp⟩ := Finset.mem_biUnion.mp hp
  have hzp : z ∈ (tailPrismBox (start i) (height i) (primitive a (T i) (q i) (y i) p)).finsetCells := by
    rw [← tailPrismCells_box]
    exact (mem_tailPrismCells _ _ _ z).mpr ⟨hl, hu, hp⟩
  by_cases he : p = qIndex
  · subst p
    rw [show primitive a (T i) (q i) (y i) qIndex = square a (q i) from primitive_target _ _ _ _] at hzp
    exact core_subset_arena a T q y start height level length left right s
      (Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, native_q_subset_column a q start height level length left right s i hzp⟩)
  · exact Finset.mem_biUnion.mpr ⟨.inl ⟨i, ⟨p, Finset.mem_erase.mpr ⟨he, hpL⟩⟩⟩, Finset.mem_univ _, hzp⟩

theorem arena_eq {κ : Type} [Fintype κ] (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0) :
    arena a T q y start height level length left right s = coreArena a q start height level length left right s ∪
      Finset.univ.biUnion (localArena a T q y start height) := by
  ext z
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp h
    cases p with
    | inl p => exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _,
        local_cell_subset a T q y start height level length left right s hOrdered hX p hp⟩)
    | inr p => exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩)
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact core_subset_arena a T q y start height level length left right s h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      exact local_subset_arena a T q y start height level length left right s hOrdered hX i hi







end ContinuousRectangleTilings.PrivateWrapper

end

/-! Literal slices and projected clearance of the collective wrapper. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem tailPrismBox_slice (start : ℤ) (height : ℕ) (T : HalfOpenLatticeBox 2)
    (z : ℤ) (p : Site 2) :
    liftSite z p ∈ (tailPrismBox start height T).finsetCells ↔
      start ≤ z ∧ z < start + (height : ℤ) ∧ p ∈ T.finsetCells := by
  rw [← tailPrismCells_box, mem_tailPrismCells]
  simp only [liftSite, Fin.cons_zero, Fin.cons_succ]



namespace PrivateWrapper







end PrivateWrapper
end ContinuousRectangleTilings

end

/-!
# Actual quantitative placement of the central marked wrapper

Columns are selected against the complete rod inventory. The common
movie interval is selected against native rooms and non-target rods;
only endpoints of long target-normal rods enter that search. The true
short-coordinate exclusions then certify every common stem and spine.
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours PrivateColumnPlacement RodTerminalEscapes








theorem SelectedPlacement.sourceX {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY) :
    ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0 := by
  intro i
  have hc := h.native.terminalClear i (Finset.mem_univ _) i (Finset.mem_univ _) 0
  change q i 0 + (a : ℤ) + gap ≤ (T i).lower 0 ∨ (T i).upper 0 + (gap : ℤ) ≤ q i 0 at hc
  rcases hc with hc | hc
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)



end ContinuousRectangleTilings.PrivateWrapper

end

/-! Disjoint cells and exact marked-port residuals of selected wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours RodTerminalEscapes

theorem localArena_mem_piece {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ) (i : κ) {u : Site 3}
    (hu : u ∈ localArena a T q y start height i) :
    ∃ k : Fin 3, u ∈ (tailPrismBox (start i) (height i) (piece a (T i) (q i) (y i) k)).finsetCells := by
  have hn := (mem_tailPrismCells _ _ _ u).mp hu
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hn.2.2
  refine ⟨k, ?_⟩
  rw [← tailPrismCells_box]
  exact (mem_tailPrismCells _ _ _ u).mpr ⟨hn.1, hn.2.1, hk⟩

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}









end ContinuousRectangleTilings.PrivateWrapper

end

/-! Extend a private collector built on an aligned inner base to the
actual ambient lateral box, without aligning either physical wall. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}

theorem SelectedPlacement.arena_slice_inside_base_p2mProof_e36834b312fc
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (left right : ℤ) (hLeft : B.lower 0 ≤ left) (hRight : right ≤ B.upper 0) (z : ℤ) :
    {p | liftSite z p ∈ arena a T q y start height level length left right spineY} ⊆ B.cells := by
  have hQ (i : κ) (j : Fin 2) : B.lower j ≤ q i j ∧ q i j + (a : ℤ) ≤ B.upper j := by
    have hh := S.native.columns i (Finset.mem_univ _) j
    omega
  have hSpine : B.lower 1 ≤ spineY ∧ spineY + (a : ℤ) ≤ B.upper 1 := by
    have hl := S.spineLower
    have hu := S.spineUpper
    omega
  intro p hp
  rw [arena_eq a T q y start height level length left right spineY
    (fun i j => (S.sourceInside i j).2.1) S.sourceX] at hp
  rcases Finset.mem_union.mp hp with hCore | hLocal
  · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hCore
    cases v with
    | inl i =>
      have hh := ((tailPrismBox_slice _ _ _ _ _).mp hv).2.2
      have hP := ((square a (q i)).mem_finsetCells_iff _).mp hh
      intro j
      exact ⟨(hQ i j).1.trans (hP j).1, (hP j).2.trans_le (hQ i j).2⟩
    | inr v =>
      cases v with
      | inl i =>
        have hh := ((tailPrismBox_slice _ _ _ _ _).mp hv).2.2
        have hP := ((PrivateColumnComb.stem a (q i) spineY).mem_finsetCells_iff _).mp hh
        intro j
        fin_cases j
        · have hx := PrivateColumnComb.stem_xbounds a (q i) spineY p hh
          exact ⟨(hQ i 0).1.trans hx.1, hx.2.trans_le (hQ i 0).2⟩
        · have hy := hP 1
          change B.lower 1 ≤ p 1 ∧ p 1 < B.upper 1
          by_cases h : q i 1 + (a : ℤ) ≤ spineY
          · simp only [PrivateColumnComb.stem, if_pos h, TerminalEscapePartition.rectangle,
              Matrix.cons_val_one, Matrix.cons_val_zero] at hy
            have hq := hQ i 1
            omega
          · simp only [PrivateColumnComb.stem, if_neg h, TerminalEscapePartition.rectangle,
              Matrix.cons_val_one, Matrix.cons_val_zero] at hy
            have hq := hQ i 1
            omega
      | inr v =>
        have hh := ((tailPrismBox_slice _ _ _ _ _).mp hv).2.2
        have hP := ((PrivateColumnComb.spine a left right spineY).mem_finsetCells_iff _).mp hh
        intro j
        fin_cases j
        · exact ⟨hLeft.trans (hP 0).1, (hP 0).2.trans_le hRight⟩
        · exact ⟨hSpine.1.trans (hP 1).1, (hP 1).2.trans_le hSpine.2⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hLocal
    obtain ⟨k, hk⟩ := localArena_mem_piece a T q y start height i hi
    have hp := ((tailPrismBox_slice _ _ _ _ _).mp hk).2.2
    have hP := ((piece a (T i) (q i) (y i) k).mem_finsetCells_iff _).mp hp
    intro j
    have hb := S.native.escape.inside i (Finset.mem_univ _) k j
    exact ⟨hb.1.trans (hP j).1, (hP j).2.trans_le hb.2⟩



end ContinuousRectangleTilings.PrivateWrapper

end

theorem solution : type_of% @ContinuousRectangleTilings.PrivateWrapper.SelectedPlacement.arena_slice_inside_base_p2mProof_e36834b312fc := @ContinuousRectangleTilings.PrivateWrapper.SelectedPlacement.arena_slice_inside_base_p2mProof_e36834b312fc
