-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_alignedPrivateCollector_edges_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:23:24.919717+00:00
-- url     : https://prove2.me/submissions/87401e6b-b967-4259-aac4-54f82c09e396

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_29.hex_0e.Def_RectangleTilingsPrivateColumnDeparture
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_bc.hex_ab.Def_RectangleTilingsPrivateCollectorInventories
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3b.hex_b0.Def_RectangleTilingsMarkedNativeEscapes
import Definitions.hex_a2.hex_76.Def_RectangleTilingsCombPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Theorems.hex_60.hex_52.Thm_ContinuousRectangleTilings_DirectedFacePacket_exists_closedFaceWindowInventory
import Theorems.hex_1c.hex_b6.Thm_ContinuousRectangleTilings_ExteriorFatChart_closedFace_of_full_obstacle
import Theorems.hex_a6.hex_35.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_oneSidedNativeOutlets_three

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











theorem source_mem (a : ℕ) (T : HalfOpenLatticeBox 2) (y : ℤ) :
    T.finsetCells ⊆ (sourceLeg a T y).finsetCells := by
  intro u hu
  have hh := (T.mem_finsetCells_iff u).mp hu
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · exact hh 0
  · change min (T.lower 1) y ≤ u 1 ∧ u 1 < max (T.upper 1) (y + a)
    exact ⟨(min_le_left _ _).trans (hh 1).1, (hh 1).2.trans_le (le_max_left _ _)⟩

theorem target_mem (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    (square a q).finsetCells ⊆ (piece a T q y 2).finsetCells := by
  intro u hu
  have hh := ((square a q).mem_finsetCells_iff u).mp hu
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · exact hh 0
  · change min (q 1) y ≤ u 1 ∧ u 1 < max (q 1) y + a
    have hm := le_max_left (q 1) y
    have hl := (hh 1).1
    have hu := (hh 1).2
    change u 1 < q 1 + (a : ℤ) at hu
    exact ⟨(min_le_left _ _).trans hl, by omega⟩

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







theorem index_card {κ : Type} [Fintype κ] : Fintype.card (Index κ) = 2 * Fintype.card κ + 1 := by
  simp only [Index, Fintype.card_sum, Fintype.card_unit]
  omega



theorem tail_disjoint (A B : HalfOpenLatticeBox 2) (h : Disjoint A.finsetCells B.finsetCells)
    (s t : ℤ) (hA hB : ℕ) :
    Disjoint (tailPrismBox s hA A).finsetCells (tailPrismBox t hB B).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  rw [← tailPrismCells_box] at hu hv
  exact Finset.disjoint_left.mp h ((mem_tailPrismCells _ _ _ u).mp hu).2.2
    ((mem_tailPrismCells _ _ _ u).mp hv).2.2

theorem square_square_disjoint (a : ℕ) (p q : Site 2)
    (h : p 0 + (a : ℤ) ≤ q 0 ∨ q 0 + (a : ℤ) ≤ p 0) :
    Disjoint (square a p).finsetCells (square a q).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hp := (((square a p).mem_finsetCells_iff u).mp hu) 0
  have hq := (((square a q).mem_finsetCells_iff u).mp hv) 0
  change p 0 ≤ u 0 ∧ u 0 < p 0 + (a : ℤ) at hp
  change q 0 ≤ u 0 ∧ u 0 < q 0 + (a : ℤ) at hq
  rcases h with h | h <;> omega

theorem stem_xbounds (a : ℕ) (q : Site 2) (s : ℤ) (u : Site 2)
    (hu : u ∈ (stem a q s).finsetCells) : q 0 ≤ u 0 ∧ u 0 < q 0 + a := by
  have hh := (((stem a q s).mem_finsetCells_iff u).mp hu) 0
  by_cases h : q 1 + a ≤ s <;> simpa only [stem, h, if_true, if_false, rectangle, Matrix.cons_val_zero] using hh

theorem square_stem_disjoint (a : ℕ) (p q : Site 2) (s : ℤ)
    (h : p 0 + (a : ℤ) ≤ q 0 ∨ q 0 + (a : ℤ) ≤ p 0) :
    Disjoint (square a p).finsetCells (stem a q s).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hp := (((square a p).mem_finsetCells_iff u).mp hu) 0
  have hq := stem_xbounds a q s u hv
  change p 0 ≤ u 0 ∧ u 0 < p 0 + (a : ℤ) at hp
  rcases h with h | h <;> omega

theorem square_own_stem_disjoint (a : ℕ) (q : Site 2) (s : ℤ) :
    Disjoint (square a q).finsetCells (stem a q s).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hp := (((square a q).mem_finsetCells_iff u).mp hu) 1
  have hq := (((stem a q s).mem_finsetCells_iff u).mp hv) 1
  change q 1 ≤ u 1 ∧ u 1 < q 1 + (a : ℤ) at hp
  by_cases h : q 1 + a ≤ s
  · simp only [stem, if_pos h, rectangle, Matrix.cons_val_one, Matrix.cons_val_zero] at hq
    omega
  · simp only [stem, if_neg h, rectangle, Matrix.cons_val_one, Matrix.cons_val_zero] at hq
    omega

theorem stem_stem_disjoint (a : ℕ) (p q : Site 2) (s : ℤ)
    (h : p 0 + (a : ℤ) ≤ q 0 ∨ q 0 + (a : ℤ) ≤ p 0) :
    Disjoint (stem a p s).finsetCells (stem a q s).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hp := stem_xbounds a p s u hu
  have hq := stem_xbounds a q s u hv
  rcases h with h | h <;> omega

theorem square_spine_disjoint (a : ℕ) (q : Site 2) (left right s : ℤ)
    (h : q 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q 1) :
    Disjoint (square a q).finsetCells (spine a left right s).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hp := (((square a q).mem_finsetCells_iff u).mp hu) 1
  have hq := (((spine a left right s).mem_finsetCells_iff u).mp hv) 1
  change q 1 ≤ u 1 ∧ u 1 < q 1 + (a : ℤ) at hp
  change s ≤ u 1 ∧ u 1 < s + (a : ℤ) at hq
  rcases h with h | h <;> omega

theorem stem_spine_disjoint (a : ℕ) (q : Site 2) (left right s : ℤ) :
    Disjoint (stem a q s).finsetCells (spine a left right s).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hp := (((stem a q s).mem_finsetCells_iff u).mp hu) 1
  have hq := (((spine a left right s).mem_finsetCells_iff u).mp hv) 1
  change s ≤ u 1 ∧ u 1 < s + (a : ℤ) at hq
  by_cases h : q 1 + a ≤ s
  · simp only [stem, if_pos h, rectangle, Matrix.cons_val_one, Matrix.cons_val_zero] at hp
    omega
  · simp only [stem, if_neg h, rectangle, Matrix.cons_val_one, Matrix.cons_val_zero] at hp
    omega

theorem cells_disjoint {κ : Type} (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ)
    (hX : Pairwise fun i j => q i 0 + (a : ℤ) ≤ q j 0 ∨ q j 0 + (a : ℤ) ≤ q i 0)
    (hY : ∀ i, q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1) :
    Pairwise fun i j => Disjoint (cell a q start height level length left right s i).finsetCells
      (cell a q start height level length left right s j).finsetCells := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j => exact tail_disjoint _ _ (square_square_disjoint a _ _ (hX (fun h => hij (congrArg Sum.inl h)))) _ _ _ _
    | inr j =>
      cases j with
      | inl j =>
        by_cases he : i = j
        · subst j
          exact tail_disjoint _ _ (square_own_stem_disjoint a _ s) _ _ _ _
        · exact tail_disjoint _ _ (square_stem_disjoint a _ _ s (hX he)) _ _ _ _
      | inr j => exact tail_disjoint _ _ (square_spine_disjoint a _ left right s (hY i)) _ _ _ _
  | inr i =>
    cases j with
    | inl j =>
      cases i with
      | inl i =>
        by_cases he : i = j
        · subst j
          exact (tail_disjoint _ _ (square_own_stem_disjoint a _ s) _ _ _ _).symm
        · exact (tail_disjoint _ _ (square_stem_disjoint a _ _ s (hX (Ne.symm he))) _ _ _ _).symm
      | inr i => exact (tail_disjoint _ _ (square_spine_disjoint a _ left right s (hY j)) _ _ _ _).symm
    | inr j =>
      cases i with
      | inl i =>
        cases j with
        | inl j => exact tail_disjoint _ _ (stem_stem_disjoint a _ _ s (hX (fun h => hij (congrArg (fun x => Sum.inr (Sum.inl x)) h)))) _ _ _ _
        | inr j => exact tail_disjoint _ _ (stem_spine_disjoint a _ left right s) _ _ _ _
      | inr i =>
        cases j with
        | inl j => exact (tail_disjoint _ _ (stem_spine_disjoint a _ left right s) _ _ _ _).symm
        | inr j => exact (hij (by cases i; cases j; rfl)).elim

theorem tail_fat_y (a : ℕ) (A B : HalfOpenLatticeBox 2) (s t : ℤ) (hA hB : ℕ)
    (hFace : A.upper 1 = B.lower 1 ∨ B.upper 1 = A.lower 1)
    (hX : (a : ℤ) ≤ min (A.upper 0) (B.upper 0) - max (A.lower 0) (B.lower 0))
    (hN : (a : ℤ) ≤ min (s + hA) (t + hB) - max s t) :
    FatRectangularFaceAdjacent a (tailPrismBox s hA A) (tailPrismBox t hB B) := by
  refine ⟨2, hFace, ?_⟩
  intro j hj
  fin_cases j
  · exact hN
  · exact hX
  · exact (hj rfl).elim

theorem column_stem_contact (a : ℕ) (q : Site 2) (start level s : ℤ) (height length : ℕ)
    (hH : a ≤ length) (hNormal : start ≤ level ∧ level + (length : ℤ) ≤ start + height)
    (hY : q 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q 1) :
    FatRectangularFaceAdjacent a (tailPrismBox start height (square a q))
      (tailPrismBox level length (stem a q s)) := by
  apply tail_fat_y a _ _ _ _ _ _ ?_ ?_ ?_
  · by_cases h : q 1 + a ≤ s
    · exact Or.inl (by simp [stem, h, square, rectangle])
    · exact Or.inr (by simp [stem, h, square, rectangle])
  · by_cases h : q 1 + a ≤ s <;> simp [stem, h, square, rectangle]
  · rw [min_eq_right hNormal.2, max_eq_right hNormal.1]
    simpa only [add_sub_cancel_left] using Int.ofNat_le.mpr hH

theorem stem_spine_contact (a : ℕ) (q : Site 2) (level left right s : ℤ) (length : ℕ)
    (hH : a ≤ length) (hX : left ≤ q 0 ∧ q 0 + (a : ℤ) ≤ right) :
    FatRectangularFaceAdjacent a (tailPrismBox level length (stem a q s))
      (tailPrismBox level length (spine a left right s)) := by
  apply tail_fat_y a _ _ _ _ _ _ ?_ ?_ ?_
  · by_cases h : q 1 + a ≤ s
    · exact Or.inl (by simp [stem, h, spine, rectangle])
    · exact Or.inr (by simp [stem, h, spine, rectangle])
  · by_cases h : q 1 + a ≤ s <;>
      simp only [stem, h, if_true, if_false, spine, rectangle, Matrix.cons_val_zero,
        min_eq_left hX.2, max_eq_left hX.1, add_sub_cancel_left, le_refl]
  · simpa only [min_self, max_self, add_sub_cancel_left] using Int.ofNat_le.mpr hH

theorem connected {κ : Type} (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (hH : a ≤ length)
    (hNormal : ∀ i, start i ≤ level ∧ level + (length : ℤ) ≤ start i + height i)
    (hX : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hY : ∀ i, q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1) :
    ∀ i, Relation.ReflTransGen (fun i j => FatRectangularFaceAdjacent a
      (cell a q start height level length left right s i) (cell a q start height level length left right s j))
      (.inr (.inr ())) i := by
  intro i
  cases i with
  | inl i =>
    have hp : Relation.ReflTransGen (fun i j : Index κ => FatRectangularFaceAdjacent a
        (cell a q start height level length left right s i) (cell a q start height level length left right s j))
        (.inr (.inr ())) (.inr (.inl i)) :=
      Relation.ReflTransGen.single (fatRectangularFaceAdjacent_symm _
        (stem_spine_contact a (q i) level left right s length hH (hX i)))
    exact hp.tail
      (fatRectangularFaceAdjacent_symm _ (column_stem_contact a (q i) (start i) level s (height i) length hH (hNormal i) (hY i)))
  | inr i =>
    cases i with
    | inl i => exact Relation.ReflTransGen.single (fatRectangularFaceAdjacent_symm _
        (stem_spine_contact a (q i) level left right s length hH (hX i)))
    | inr i => cases i; exact .refl

theorem cells_fat {κ : Type} (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ) (hH : a ≤ length)
    (hNormal : ∀ i, start i ≤ level ∧ level + (length : ℤ) ≤ start i + height i)
    (hWidth : (a : ℤ) ≤ right - left)
    (hY : ∀ i, q i 1 + (a : ℤ) + a ≤ s ∨ s + (a : ℤ) + a ≤ q i 1) :
    ∀ i j, (a : ℤ) ≤ (cell a q start height level length left right s i).upper j -
      (cell a q start height level length left right s i).lower j := by
  intro i j
  cases i with
  | inl i =>
    refine Fin.cases ?_ (fun j => ?_) j
    · change (a : ℤ) ≤ start i + (height i : ℤ) - start i
      have hh := Int.ofNat_le.mpr hH
      have hn := hNormal i
      omega
    · change (a : ℤ) ≤ q i j + a - q i j
      omega
  | inr i =>
    cases i with
    | inl i =>
      refine Fin.cases ?_ (fun j => ?_) j
      · change (a : ℤ) ≤ level + (length : ℤ) - level
        have hh := Int.ofNat_le.mpr hH
        omega
      · change (a : ℤ) ≤ (stem a (q i) s).upper j - (stem a (q i) s).lower j
        fin_cases j
        · by_cases hb : q i 1 + a ≤ s
          · simp only [stem, if_pos hb]
            change (a : ℤ) ≤ q i 0 + a - q i 0
            omega
          · simp only [stem, if_neg hb]
            change (a : ℤ) ≤ q i 0 + a - q i 0
            omega
        · by_cases hb : q i 1 + a ≤ s
          · simp only [stem, if_pos hb]
            change (a : ℤ) ≤ s - (q i 1 + a)
            rcases hY i with h | h <;> omega
          · simp only [stem, if_neg hb]
            change (a : ℤ) ≤ q i 1 - (s + a)
            rcases hY i with h | h <;> omega
    | inr i =>
      refine Fin.cases ?_ (fun j => ?_) j
      · change (a : ℤ) ≤ level + (length : ℤ) - level
        have hh := Int.ofNat_le.mpr hH
        omega
      · fin_cases j
        · exact hWidth
        · change (a : ℤ) ≤ s + a - s
          omega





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

theorem column_contains_common {κ : Type} (start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (i : κ) :
    columnStart start level i ≤ level ∧ level + (length : ℤ) ≤
      columnStart start level i + columnHeight start height level length i := by
  rw [columnHeight_cast]
  exact ⟨min_le_right _ _, by have hh := le_max_right (start i + height i) (level + length); dsimp [columnFinish]; omega⟩

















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

/-! Exact raw physical punctures under enclosure and wrapper attachment. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem protected_enclosure_partition {d : ℕ} {ι : Type*}
    (B W : Finset (Site d)) (I : Finset ι) (E R : ι → Finset (Site d))
    (hES : ∀ r ∈ I, E r ⊆ B \ W) (hRE : ∀ r ∈ I, R r ⊆ E r)
    (hPair : (I : Set ι).PairwiseDisjoint E) :
    (B \ (W ∪ I.biUnion E)) ∪ (I.biUnion fun r => E r \ R r) = B \ (W ∪ I.biUnion R) := by
  classical
  ext u
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨huB, hNo⟩ := Finset.mem_sdiff.mp h
      refine Finset.mem_sdiff.mpr ⟨huB, ?_⟩
      intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact hNo (Finset.mem_union_left _ hu)
      · obtain ⟨r, hr, hu⟩ := Finset.mem_biUnion.mp hu
        exact hNo (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, hRE r hr hu⟩))
    · obtain ⟨r, hr, huRegion⟩ := Finset.mem_biUnion.mp h
      obtain ⟨huE, huR⟩ := Finset.mem_sdiff.mp huRegion
      have huBW := Finset.mem_sdiff.mp (hES r hr huE)
      refine Finset.mem_sdiff.mpr ⟨huBW.1, ?_⟩
      intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact huBW.2 hu
      · obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
        by_cases he : r = t
        · subst t
          exact huR hut
        · exact Finset.disjoint_left.mp (hPair hr ht he) huE (hRE t ht hut)
  · intro h
    obtain ⟨huB, hNo⟩ := Finset.mem_sdiff.mp h
    by_cases he : u ∈ I.biUnion E
    · obtain ⟨r, hr, huE⟩ := Finset.mem_biUnion.mp he
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_sdiff.mpr
        ⟨huE, fun huR => hNo (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, huR⟩))⟩⟩
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨huB, fun hu => (Finset.mem_union.mp hu).elim
        (fun huW => hNo (Finset.mem_union_left _ huW)) he⟩







end ContinuousRectangleTilings

end

/-! Install several literal old fragments in each marked native chart cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- Each native receiver owns one full marked cell and a bounded finite
family of old boxes. Empty cells receive the genuinely empty inventory.
The installed global inventory has exactly the original physical union. -/
theorem ExteriorFatChart.install_markedHoleFamilies {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) {κ : Type} [Fintype κ]
    (mark : κ → Fin A.count) (hInj : Function.Injective mark)
    (nativeCount : κ → ℕ) (nativeHole : ∀ i, Fin (nativeCount i) → HalfOpenLatticeBox 3)
    (oldCount minimum oldBound clearance : ℕ)
    (hCount : ∀ i, nativeCount i ≤ oldCount)
    (hNest : ∀ i p, (nativeHole i p).IsNestedIn (A.cell (mark i)))
    (hWidth : ∀ i p j, (minimum : ℤ) ≤ (nativeHole i p).upper j - (nativeHole i p).lower j ∧
      (nativeHole i p).upper j - (nativeHole i p).lower j ≤ (oldBound : ℤ))
    (hClear : ∀ i p, A.HoleClear clearance (mark i) (nativeHole i p))
    (hSep : ∀ i, Pairwise fun p q => (nativeHole i p).SeparatedBy (nativeHole i q) (clearance : ℤ)) :
    ∃ (n : Fin A.count → ℕ) (H : ∀ v, Fin (n v) → HalfOpenLatticeBox 3),
      (∀ v, n v ≤ oldCount) ∧
      (∀ v p, (H v p).IsNestedIn (A.cell v)) ∧
      (∀ v p j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
        (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) ∧
      (∀ v p, A.HoleClear clearance v (H v p)) ∧
      (∀ v, Pairwise fun p q => (H v p).SeparatedBy (H v q) (clearance : ℤ)) ∧
      (Finset.univ.biUnion fun v => Finset.univ.biUnion fun p => (H v p).finsetCells) =
        Finset.univ.biUnion (fun i => Finset.univ.biUnion fun p => (nativeHole i p).finsetCells) := by
  classical
  let family (i : κ) := Finset.univ.biUnion fun p => (nativeHole i p).finsetCells
  let regionAt (v : Fin A.count) := (Finset.univ.filter fun i => mark i = v).biUnion family
  have perCell (v : Fin A.count) : ∃ (n : ℕ) (H : Fin n → HalfOpenLatticeBox 3),
      n ≤ oldCount ∧ (Finset.univ.biUnion fun p => (H p).finsetCells) = regionAt v ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (oldBound : ℤ)) ∧
      (∀ p, A.HoleClear clearance v (H p)) ∧
      Pairwise (fun p q => (H p).SeparatedBy (H q) (clearance : ℤ)) := by
    by_cases h : ∃ i, mark i = v
    · obtain ⟨i, rfl⟩ := h
      have hs : (Finset.univ.filter fun k => mark k = mark i) = {i} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact hInj.eq_iff
      refine ⟨nativeCount i, nativeHole i, hCount i, ?_, hNest i, hWidth i, hClear i, hSep i⟩
      dsimp [regionAt]
      rw [hs, Finset.singleton_biUnion]
    · have hs : (Finset.univ.filter fun i => mark i = v) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact h ⟨i, (Finset.mem_filter.mp hi).2⟩
      refine ⟨0, Fin.elim0, Nat.zero_le _, ?_, fun p => Fin.elim0 p,
        fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
      dsimp [regionAt]
      rw [hs, Finset.biUnion_empty]
      simp
  choose n H hN hLiteral hNesting hThickness hClearance hSeparate using perCell
  refine ⟨n, H, hN, hNesting, hThickness, hClearance, hSeparate, ?_⟩
  ext x
  simp only [hLiteral, regionAt, family, Finset.mem_biUnion, Finset.mem_univ,
    Finset.mem_filter, true_and]
  exact ⟨fun ⟨_, i, _, p, hx⟩ => ⟨i, p, hx⟩,
    fun ⟨i, p, hx⟩ => ⟨mark i, i, rfl, p, hx⟩⟩

/-- Positive central bulk around many bounded old fragments per native
receiver. The common protected face is represented by the checked
`HoleClear` predicate, so it may be an internal cap/finger interface. -/
theorem TwoAxisCondition.exists_positiveMarkedFaceHoleFamilies_three_periodBound
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧
      ∀ N oldCount oldBound : ℕ, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region) {κ : Type} [Fintype κ]
        (mark : κ → Fin A.count) (nativeCount : κ → ℕ)
        (nativeHole : ∀ i, Fin (nativeCount i) → HalfOpenLatticeBox 3),
      Function.Injective mark → A.count ≤ N → (∀ i, nativeCount i ≤ oldCount) →
      (∀ i p, (nativeHole i p).IsNestedIn (A.cell (mark i))) →
      (∀ i p j, (minimum : ℤ) ≤ (nativeHole i p).upper j - (nativeHole i p).lower j ∧
        (nativeHole i p).upper j - (nativeHole i p).lower j ≤ (oldBound : ℤ)) →
      (∀ i p, A.HoleClear clearance (mark i) (nativeHole i p)) →
      (∀ i, Pairwise fun p q => (nativeHole i p).SeparatedBy (nativeHole i q) (clearance : ℤ)) →
      finiteRegionCharge P (region \ Finset.univ.biUnion (fun i =>
        Finset.univ.biUnion fun p => (nativeHole i p).finsetCells)) = 0 →
      FiniteRegionTiling P (region \ Finset.univ.biUnion (fun i =>
        Finset.univ.biUnion fun p => (nativeHole i p).finsetCells)) := by
  obtain ⟨D, hD, hFill⟩ := hP.exists_positiveExteriorFatChart_faceHoles_three_periodBound
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, hMinimumPeriod, hFill⟩ := hFill M hM hDM
  refine ⟨minimum, hMin, hMinimumPeriod, fun N oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, hFill⟩ := hFill N oldCount oldBound
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro region A κ inst mark nativeCount nativeHole hInj hN hCount hNest hWidth hHoleClear hSep hZero
  obtain ⟨n, H, hN', hNest', hWidth', hClear', hSep', hExact⟩ := A.install_markedHoleFamilies
    mark hInj nativeCount nativeHole oldCount minimum oldBound clearance hCount hNest hWidth hHoleClear hSep
  have hResult := hFill A n H hN hN' hNest' hWidth' hClear' hSep'
  dsimp only at hResult
  rw [hExact] at hResult
  exact hResult hZero

theorem TwoAxisCondition.exists_positiveMarkedFaceHoleFamilies_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ N oldCount oldBound : ℕ, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region) {κ : Type} [Fintype κ]
        (mark : κ → Fin A.count) (nativeCount : κ → ℕ)
        (nativeHole : ∀ i, Fin (nativeCount i) → HalfOpenLatticeBox 3),
      Function.Injective mark → A.count ≤ N → (∀ i, nativeCount i ≤ oldCount) →
      (∀ i p, (nativeHole i p).IsNestedIn (A.cell (mark i))) →
      (∀ i p j, (minimum : ℤ) ≤ (nativeHole i p).upper j - (nativeHole i p).lower j ∧
        (nativeHole i p).upper j - (nativeHole i p).lower j ≤ (oldBound : ℤ)) →
      (∀ i p, A.HoleClear clearance (mark i) (nativeHole i p)) →
      (∀ i, Pairwise fun p q => (nativeHole i p).SeparatedBy (nativeHole i q) (clearance : ℤ)) →
      finiteRegionCharge P (region \ Finset.univ.biUnion (fun i =>
        Finset.univ.biUnion fun p => (nativeHole i p).finsetCells)) = 0 →
      FiniteRegionTiling P (region \ Finset.univ.biUnion (fun i =>
        Finset.univ.biUnion fun p => (nativeHole i p).finsetCells)) :=
  (hP.exists_positiveMarkedFaceHoleFamilies_three_periodBound).imp fun _ h =>
    And.intro h.1 (fun M hM hDM =>
      (h.2 M hM hDM).imp fun _ hm => And.intro hm.1 hm.2.2)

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

theorem SelectedPlacement.local_disjoint
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY) :
    Pairwise fun i k => Disjoint (localArena a T q y start height i) (localArena a T q y start height k) := by
  intro i k hik
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨s, hs⟩ := localArena_mem_piece a T q y start height i hu
  obtain ⟨t, ht⟩ := localArena_mem_piece a T q y start height k hv
  exact Finset.disjoint_left.mp
    ((h.native.localPair i (Finset.mem_univ _) k (Finset.mem_univ _) hik s t).disjoint_finsetCells
      (Int.natCast_nonneg gap)) hs ht

theorem SelectedPlacement.local_foreign_column_disjoint
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (i k : κ) (hik : i ≠ k) :
    Disjoint (localArena a T q y start height i)
      (coreCell a q start height level length (leftEdge B margin) (rightEdge B margin) spineY (.inl k)).finsetCells := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hn := (mem_tailPrismCells _ _ _ u).mp hu
  obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hn.2.2
  change u ∈ (tailPrismBox (columnStart start level k) (columnHeight start height level length k) (square a (q k))).finsetCells at hv
  rw [← tailPrismCells_box] at hv
  have hk := (mem_tailPrismCells _ _ _ u).mp hv
  exact Finset.disjoint_left.mp
    ((h.native.escape.foreign i (Finset.mem_univ _) s k (Finset.mem_univ _) (Ne.symm hik)).disjoint_finsetCells
      (Int.natCast_nonneg gap)) hs hk.2.2





end ContinuousRectangleTilings.PrivateWrapper

end

/-! Remove native rooms from private columns at their literal departure faces. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open SparseDetours TerminalEscapes



theorem column_sdiff_native (a : ℕ) (q : Site 2) (start level : ℤ) (height length : ℕ)
    (hNormal : level + (length : ℤ) ≤ start ∨ start + (height : ℤ) ≤ level) :
    (tailPrismBox (columnStart (fun _ : Unit => start) level ())
      (columnHeight (fun _ : Unit => start) (fun _ => height) level length ()) (square a q)).finsetCells \
      (tailPrismBox start height (square a q)).finsetCells =
    (tailPrismBox (columnStart (fun _ : Unit => departure start height level length) level ())
      (columnHeight (fun _ : Unit => departure start height level length) (fun _ => 0) level length ())
      (square a q)).finsetCells := by
  classical
  ext u
  simp only [Finset.mem_sdiff, ← tailPrismCells_box, mem_tailPrismCells, columnHeight_cast]
  simp only [columnStart, columnFinish, Pi.zero_apply, Nat.cast_zero, add_zero]
  rcases hNormal with hBelow | hAbove
  · rw [departure, if_pos hBelow]
    have h1 : level ≤ start := by omega
    have h2 : level + (length : ℤ) ≤ start + (height : ℤ) := by omega
    rw [min_eq_right h1, max_eq_left h2, max_eq_left hBelow]
    constructor
    · rintro ⟨⟨hl, hu, hp⟩, hn⟩
      have hlt : u 0 < start := by
        by_contra! hs
        exact hn ⟨hs, by omega, hp⟩
      exact ⟨hl, by omega, hp⟩
    · rintro ⟨hl, hu, hp⟩
      exact ⟨⟨hl, by omega, hp⟩, by rintro ⟨hs, _, _⟩; omega⟩
  · by_cases hBelow : level + (length : ℤ) ≤ start
    · have he : start = level ∧ height = 0 ∧ length = 0 := by omega
      rcases he with ⟨rfl, rfl, rfl⟩
      simp [departure]
      omega
    · rw [departure, if_neg hBelow]
      have h1 : start ≤ level := by omega
      have h2 : start + (height : ℤ) ≤ level + (length : ℤ) := by omega
      rw [min_eq_left h1, max_eq_right h2, min_eq_left hAbove]
      constructor
      · rintro ⟨⟨hl, hu, hp⟩, hn⟩
        have hge : start + (height : ℤ) ≤ u 0 := by
          by_contra! hs
          exact hn ⟨hl, hs, hp⟩
        exact ⟨hge, by omega, hp⟩
      · rintro ⟨hl, hu, hp⟩
        exact ⟨⟨by omega, by omega, hp⟩, by rintro ⟨_, hs, _⟩; omega⟩



theorem native_inter_column {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right spineY : ℤ) (i : κ) :
    localArena a T q y start height i ∩
      (coreCell a q start height level length left right spineY (.inl i)).finsetCells =
      (tailPrismBox (start i) (height i) (square a (q i))).finsetCells := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨hn, hc⟩ := Finset.mem_inter.mp hu
    obtain ⟨hl, hh, _⟩ := (mem_tailPrismCells _ _ _ u).mp hn
    change u ∈ (tailPrismBox (columnStart start level i) (columnHeight start height level length i)
      (square a (q i))).finsetCells at hc
    rw [← tailPrismCells_box] at hc ⊢
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, ((mem_tailPrismCells _ _ _ u).mp hc).2.2⟩
  · intro hu
    refine Finset.mem_inter.mpr ⟨?_, native_q_subset_column a q start height level length left right spineY i hu⟩
    rw [← tailPrismCells_box] at hu
    obtain ⟨hl, hh, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh,
      piece_subset_cells a (T i) (q i) (y i) 2 (target_mem a (T i) (q i) (y i) hp)⟩



end ContinuousRectangleTilings.PrivateWrapper

end

/-! Actual departure faces receive the unchanged native packet fragments. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

theorem PrivateWrapper.departure_interval_fits (start level : ℤ) (height length gap receivingHeight : ℕ)
    (hHeight : 0 < height) (hReceiving : receivingHeight ≤ gap)
    (hCommon : level + (length : ℤ) + gap ≤ start ∨ start + (height : ℤ) + gap ≤ level) :
    let dep := PrivateWrapper.departure start height level length
    let low := PrivateWrapper.columnStart (fun _ : Unit => dep) level ()
    let high := low + PrivateWrapper.columnHeight (fun _ : Unit => dep) (fun _ => 0) level length ()
    let before := decide (level + (length : ℤ) ≤ start)
    low ≤ (if before then start - (receivingHeight : ℤ) else start + height) ∧
      (if before then start else start + height + (receivingHeight : ℤ)) ≤ high ∧
      (if before then high else low) = dep ∧
      (if before then start else start + (height : ℤ)) = dep := by
  dsimp only
  have hh : (0 : ℤ) < height := Int.natCast_pos.mpr hHeight
  have hr := Int.ofNat_le.mpr hReceiving
  simp only [PrivateWrapper.columnHeight_cast, PrivateWrapper.columnStart, PrivateWrapper.columnFinish,
    Nat.cast_zero, add_zero]
  by_cases hb : level + (length : ℤ) ≤ start
  · have hc : level + (length : ℤ) + gap ≤ start := by rcases hCommon with hc | hc <;> omega
    simp only [PrivateWrapper.departure, if_pos hb, decide_eq_true hb, if_true,
      min_eq_right (by omega : level ≤ start), max_eq_left hb]
    exact ⟨by omega, by omega, by omega, True.intro⟩
  · have hc : start + (height : ℤ) + gap ≤ level := by rcases hCommon with hc | hc <;> omega
    have hs : start + (height : ℤ) ≤ level := by omega
    have he : start + (height : ℤ) ≤ level + (length : ℤ) := by omega
    simp only [PrivateWrapper.departure, if_neg hb, decide_eq_false hb, Bool.false_eq_true, if_false,
      min_eq_left hs, max_eq_right he]
    exact ⟨le_rfl, by omega, True.intro, True.intro⟩



section Selected

variable {κ ι : Type} [Fintype κ]
  {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
  {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
  {N rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
    (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
    N rodCount mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)

include G S



end Selected

end ContinuousRectangleTilings

end

/-! Join early positive native pieces and late positive packet-avoiding bulk. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

/-- Each native piece positively fills its local complement together
with its literal outgoing packet. The bulk avoids exactly those
packets. Its neutrality follows from the full physical charge equation,
without requiring any individual native charge to vanish. -/
theorem FiniteRegionTiling.close_nativePacketBulk {d : ℕ} {P : Finset (Box d)} {κ : Type*}
    (I : Finset κ) (B reserved : Finset (Site d))
    (node old output : κ → Finset (Site d))
    (hNodeInside : ∀ i ∈ I, node i ⊆ B \ reserved)
    (hOld : ∀ i ∈ I, old i ⊆ node i)
    (hNodePair : (I : Set κ).PairwiseDisjoint node)
    (hOutput : ∀ i ∈ I, output i ⊆ B \ (reserved ∪ I.biUnion node))
    (hOutputPair : (I : Set κ).PairwiseDisjoint output)
    (hNative : ∀ i ∈ I, FiniteRegionTiling P ((node i \ old i) ∪ output i))
    (hBulk : finiteRegionCharge P ((B \ (reserved ∪ I.biUnion node)) \ I.biUnion output) = 0 →
      FiniteRegionTiling P ((B \ (reserved ∪ I.biUnion node)) \ I.biUnion output))
    (hWhole : finiteRegionCharge P (B \ (reserved ∪ I.biUnion old)) = 0) :
    FiniteRegionTiling P (B \ (reserved ∪ I.biUnion old)) := by
  classical
  let exterior := B \ (reserved ∪ I.biUnion node)
  let outputs := I.biUnion output
  let native := I.biUnion fun i => (node i \ old i) ∪ output i
  let pieces := I.biUnion fun i => node i \ old i
  have hOutputs : outputs ⊆ exterior := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    exact hOutput i hi hx
  have hExteriorNode (i : κ) (hi : i ∈ I) : Disjoint exterior (node i) := by
    apply Finset.disjoint_left.mpr
    intro x hx hn
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hn⟩))
  have hNativePair : (I : Set κ).PairwiseDisjoint (fun i => (node i \ old i) ∪ output i) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.disjoint_left.mp (hNodePair hi hj hij) (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
    · exact Finset.disjoint_left.mp (hExteriorNode i hi) (hOutput j hj hy) (Finset.mem_sdiff.mp hx).1
    · exact Finset.disjoint_left.mp (hExteriorNode j hj) (hOutput i hi hx) (Finset.mem_sdiff.mp hy).1
    · exact Finset.disjoint_left.mp (hOutputPair hi hj hij) hx hy
  have hNativeTile : FiniteRegionTiling P native := FiniteRegionTiling.biUnion I _ hNativePair hNative
  have hNativeExact : native = pieces ∪ outputs := by
    ext x
    simp only [native, pieces, outputs, Finset.mem_biUnion, Finset.mem_union]
    aesop
  have hCorePartition : pieces ∪ exterior = B \ (reserved ∪ I.biUnion old) := by
    rw [Finset.union_comm]
    exact protected_enclosure_partition B reserved I node old hNodeInside hOld hNodePair
  have hPartition : native ∪ (exterior \ outputs) = B \ (reserved ∪ I.biUnion old) := by
    rw [hNativeExact, ← hCorePartition]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hOut : x ∈ outputs → x ∈ exterior := fun hx => hOutputs hx
    tauto
  have hApart : Disjoint native (exterior \ outputs) := by
    apply Finset.disjoint_left.mpr
    intro x hx hb
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_union.mp hx with hn | ho
    · exact Finset.disjoint_left.mp (hExteriorNode i hi) (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hn).1
    · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_biUnion.mpr ⟨i, hi, ho⟩)
  have hCharge := finiteRegionCharge_union P native (exterior \ outputs) hApart
  rw [hPartition, hWhole, hNativeTile.charge_eq_zero, zero_add] at hCharge
  have hBulkTile : FiniteRegionTiling P (exterior \ outputs) := hBulk hCharge.symm
  exact hPartition ▸ hNativeTile.union hBulkTile hApart

end ContinuousRectangleTilings

end

/-! Private collector inventories for actual one-sided prism branches.
No physical-room padding hypothesis is used at a producer interface. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open SparseDetours TerminalEscapes





theorem outlet_normal_fits_departure {κ : Type} {mesh : ℕ} {T : κ → HalfOpenLatticeBox 2}
    {q : κ → Site 2} {y start : κ → ℤ} {height : κ → ℕ} {level : ℤ} {length gap : ℕ}
    {P : Finset (Box 3)} {M a K packetGap : ℕ} (i : κ)
    (X : ExteriorReceiver P M a K packetGap (branchEnclosure mesh T q y start height i))
    (hHeight : 0 < height i) (hAxis : X.axis = 0)
    (hReflected : X.reflected = decide (level + (length : ℤ) ≤ start i))
    (hOutputHeight : X.height ≤ gap)
    (hCommon : level + (length : ℤ) + gap ≤ start i ∨ start i + height i + (gap : ℤ) ≤ level) :
    let C := departureColumn mesh q start height level length i
    C.lower 0 ≤ X.receivingBox.lower 0 ∧ X.receivingBox.upper 0 ≤ C.upper 0 ∧
      (if X.reflected then C.upper 0 = start i else C.lower 0 = start i + (height i : ℤ)) ∧
      (if X.reflected then X.receivingBox.upper 0 = C.upper 0 else X.receivingBox.lower 0 = C.lower 0) := by
  intro C
  have hScalar := departure_interval_fits (start i) level (height i) length gap X.height hHeight hOutputHeight hCommon
  have hLow : C.lower 0 = columnStart (fun _ : Unit => departure (start i) (height i) level length) level () := rfl
  have hHigh : C.upper 0 = columnStart (fun _ : Unit => departure (start i) (height i) level length) level () +
      columnHeight (fun _ : Unit => departure (start i) (height i) level length) (fun _ => 0) level length () := rfl
  have hRL : X.receivingBox.lower 0 = if X.reflected then start i - (X.height : ℤ) else start i + (height i : ℤ) := by
    simp [ExteriorReceiver.receivingBox, hAxis, branchEnclosure, HalfOpenLatticeBox.farLayerBox,
      HalfOpenLatticeBox.axisSlab, tailPrismBox]
  have hRU : X.receivingBox.upper 0 = if X.reflected then start i else start i + (height i : ℤ) + (X.height : ℤ) := by
    simp [ExteriorReceiver.receivingBox, hAxis, branchEnclosure, HalfOpenLatticeBox.farLayerBox,
      HalfOpenLatticeBox.axisSlab, tailPrismBox]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hLow, hRL, hReflected]
    exact hScalar.1
  · rw [hHigh, hRU, hReflected]
    exact hScalar.2.1
  · rw [hLow, hHigh]
    have he := hScalar.2.2.1.trans hScalar.2.2.2.symm
    rw [← hReflected] at he
    cases hb : X.reflected <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at he ⊢ <;> exact he
  · rw [hRL, hRU, hLow, hHigh]
    have he := hScalar.2.2.1.trans hScalar.2.2.2.symm
    rw [← hReflected] at he
    cases hb : X.reflected <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at he ⊢ <;> exact he.symm



end ContinuousRectangleTilings.PrivateWrapper

end

/-! Positive private collectors with independently chosen literal spine ends.
The original source rooms, columns, stems and outgoing packets are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open SparseDetours TerminalEscapes

theorem SelectedPlacement.arena_sdiff_native_edges {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (left right : ℤ)
    (hT : ∀ i j, (T i).lower j ≤ (T i).upper j) :
    arena a T q y start height level length left right spineY \
      Finset.univ.biUnion (localArena a T q y start height) =
    coreArena a q (fun i => departure (start i) (height i) level length) (fun _ => 0)
      level length left right spineY := by
  classical
  let native := Finset.univ.biUnion (localArena a T q y start height)
  have hSide (F : HalfOpenLatticeBox 2) : Disjoint (tailPrismBox level length F).finsetCells native := by
    apply Finset.disjoint_left.mpr
    intro u hu hn
    rw [← tailPrismCells_box] at hu
    obtain ⟨hl, hh, _⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hs, he, _⟩ := (mem_tailPrismCells _ _ _ u).mp hi
    rcases S.commonNative i with hc | hc <;> omega
  have hCell (v : PrivateColumnComb.Index κ) :
      (coreCell a q start height level length left right spineY v).finsetCells \ native =
      (coreCell a q (fun i => departure (start i) (height i) level length) (fun _ => 0)
        level length left right spineY v).finsetCells := by
    cases v with
    | inl i =>
      let C := coreCell a q start height level length left right spineY (.inl i)
      let Q := (tailPrismBox (start i) (height i) (square a (q i))).finsetCells
      have hOwn : localArena a T q y start height i ∩ C.finsetCells = Q :=
        native_inter_column a T q y start height level length left right spineY i
      have hInter : C.finsetCells ∩ native = Q := by
        ext u
        constructor
        · rintro hu
          obtain ⟨hc, hn⟩ := Finset.mem_inter.mp hu
          obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hn
          by_cases he : i = k
          · subst k
            exact hOwn ▸ Finset.mem_inter.mpr ⟨hk, hc⟩
          · exact (Finset.disjoint_left.mp (S.local_foreign_column_disjoint k i (Ne.symm he)) hk hc).elim
        · intro hu
          have hi := native_q_subset_column a q start height level length left
            right spineY i hu
          have hn : u ∈ localArena a T q y start height i := by
            have hh : u ∈ localArena a T q y start height i ∩ C.finsetCells := hOwn.symm ▸ hu
            exact (Finset.mem_inter.mp hh).1
          exact Finset.mem_inter.mpr ⟨hi, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hn⟩⟩
      have hRemove : C.finsetCells \ native = C.finsetCells \ Q := by
        ext u
        have he : (u ∈ C.finsetCells ∧ u ∈ native) ↔ u ∈ Q := by
          simpa only [Finset.mem_inter] using Finset.ext_iff.mp hInter u
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hc, hn⟩
          exact ⟨hc, fun hq => hn (he.mpr hq).2⟩
        · rintro ⟨hc, hq⟩
          exact ⟨hc, fun hn => hq (he.mp ⟨hc, hn⟩)⟩
      refine hRemove.trans ?_
      exact column_sdiff_native a (q i) (start i) level (height i) length (by
        rcases S.commonNative i with hc | hc
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
    | inr v =>
      cases v with
      | inl i => exact Finset.sdiff_eq_self_of_disjoint (hSide (PrivateColumnComb.stem a (q i) spineY))
      | inr v =>
        exact Finset.sdiff_eq_self_of_disjoint
          (hSide (PrivateColumnComb.spine a left right spineY))
  change arena a T q y start height level length left right spineY \ native = _
  rw [arena_eq a T q y start height level length left right spineY hT S.sourceX]
  change (coreArena a q start height level length left right spineY ∪ native) \ native = _
  rw [Finset.union_sdiff_distrib, Finset.sdiff_self, Finset.union_empty]
  have hDistrib : coreArena a q start height level length left right spineY \ native =
      Finset.univ.biUnion (fun v =>
        (coreCell a q start height level length left right spineY v).finsetCells \ native) := by
    ext u
    constructor
    · rintro hu
      obtain ⟨hc, hn⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hc
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hv, hn⟩⟩
    · rintro hu
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hc, hn⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hc⟩, hn⟩
  rw [hDistrib]
  exact Finset.biUnion_congr rfl (fun v _ => hCell v)

theorem SelectedPlacement.exists_remainderChart_edges {κ ι : Type} [Fintype κ]
    {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N K M width a gap margin length q y level spineY)
    (left right : ℤ) (hWidth : (a : ℤ) ≤ right - left)
    (hX : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hT : ∀ i j, (T i).lower j ≤ (T i).upper j) (hLength : a ≤ length) (hGap : a ≤ gap) :
    ∃ A : ExteriorFatChart a
        (arena a T q y start height level length left right spineY \
          Finset.univ.biUnion (localArena a T q y start height)),
      ∃ mark : κ → Fin A.count, Function.Injective mark ∧ A.count ≤ 2 * N + 1 ∧
        ∀ i, A.cell (mark i) =
          tailPrismBox (columnStart (fun k => departure (start k) (height k) level length) level i)
            (columnHeight (fun k => departure (start k) (height k) level length) (fun _ => 0) level length i)
            (SparseDetours.square a (q i)) := by
  classical
  let dep := fun i => departure (start i) (height i) level length
  let cstart := columnStart dep level
  let cheight := columnHeight dep (fun _ => 0) level length
  let C := PrivateColumnComb.cell a q cstart cheight level length left right spineY
  have hNormal := column_contains_common dep (fun _ => 0) level length
  have hY : ∀ i, q i 1 + (a : ℤ) + a ≤ spineY ∨ spineY + (a : ℤ) + a ≤ q i 1 := by
    intro i
    have hh := S.spineColumns i
    have hg := Int.ofNat_le.mpr hGap
    rcases hh with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hY0 : ∀ i, q i 1 + (a : ℤ) ≤ spineY ∨ spineY + (a : ℤ) ≤ q i 1 := by
    intro i
    rcases hY i with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hPair : Pairwise fun i k => q i 0 + (a : ℤ) ≤ q k 0 ∨ q k 0 + (a : ℤ) ≤ q i 0 := by
    intro i k hik
    have hh := S.native.columnPair i (Finset.mem_univ _) k (Finset.mem_univ _) hik 0
    rcases hh with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hFat := PrivateColumnComb.cells_fat a q cstart cheight level length left
    right spineY hLength hNormal hWidth hY
  have hDisjoint := PrivateColumnComb.cells_disjoint a q cstart cheight level length left
    right spineY hPair hY0
  have hConnected := PrivateColumnComb.connected a q cstart cheight level length left
    right spineY hLength hNormal hX hY0
  let e : Fin (Fintype.card (PrivateColumnComb.Index κ)) ≃ PrivateColumnComb.Index κ :=
    (Fintype.equivFin _).symm
  let cell := fun v => C (e v)
  have hCover : (Finset.univ.biUnion fun v => (cell v).finsetCells) =
      coreArena a q dep (fun _ => 0) level length left right spineY := by
    ext x
    simp only [coreArena, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨e v, hv⟩, fun ⟨v, hv⟩ => ⟨e.symm v, by
      simpa only [cell, Equiv.apply_symm_apply] using hv⟩⟩
  have hPaths (v) : Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent a (cell u) (cell v))
      (e.symm (.inr (.inr ()))) v := by
    have hp : Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent a (cell u) (cell v))
        (e.symm (.inr (.inr ()))) (e.symm (e v)) :=
      Relation.ReflTransGen.lift e.symm (fun _ _ h => by
        simpa only [cell, Equiv.apply_symm_apply] using h) (hConnected (e v))
    simpa only [Equiv.symm_apply_apply] using hp
  let A : ExteriorFatChart a
      (arena a T q y start height level length left right spineY \
        Finset.univ.biUnion (localArena a T q y start height)) :=
    ⟨_, cell, e.symm (.inr (.inr ())), hCover.trans (S.arena_sdiff_native_edges left right hT).symm,
      (fun v w hvw => by
        apply Set.disjoint_left.mpr
        intro x hx hy
        exact Finset.disjoint_left.mp (hDisjoint (fun he => hvw (e.injective he)))
          (((cell v).mem_finsetCells_iff x).mpr hx) (((cell w).mem_finsetCells_iff x).mpr hy)),
      (fun v j => hFat (e v) j), hPaths⟩
  refine ⟨A, (fun i => e.symm (.inl i)), ?_, ?_, ?_⟩
  · intro i k he
    exact Sum.inl.inj (e.symm.injective he)
  · change Fintype.card (PrivateColumnComb.Index κ) ≤ 2 * N + 1
    rw [PrivateColumnComb.index_card]
    have hh := S.nativeCount
    omega
  · intro i
    change C (e (e.symm (.inl i))) = _
    rw [Equiv.apply_symm_apply]
    rfl


theorem SelectedPlacement.outlet_inventory_in_privateCollector_edges {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    (left right : ℤ)
    (hHeight : ∀ i, 0 < height i)
    {fat : ℤ} (A : ExteriorFatChart fat
      (arena mesh T q y start height level length left right spineY \
        Finset.univ.biUnion (localArena mesh T q y start height))) (hFat : 0 < fat)
    (i : κ) (mark : Fin A.count)
    (hCell : A.cell mark = departureColumn mesh q start height level length i)
    {P : Finset (Box 3)} {M a K packetGap clear : ℕ}
    (X : ExteriorReceiver P M a K packetGap (branchEnclosure mesh T q y start height i)) (ha : 0 < a)
    (hAxis : X.axis = 0) (hReflected : X.reflected = decide (level + (length : ℤ) ≤ start i))
    (hOutputHeight : X.height ≤ gap) (hGap : clear ≤ packetGap)
    (hFrame : ∀ j : Fin 2, q i j ≤ X.frame.frame.box.lower j.succ ∧ X.frame.frame.box.upper j.succ ≤ q i j + (mesh : ℤ)) :
    ∃ H : Fin X.packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = X.output ∧
      (∀ p, (H p).IsNestedIn (A.cell mark)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clear mark (H p)) ∧
      Pairwise (fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
  classical
  let old := tailPrismBox (start i) (height i) (square mesh (q i))
  have hFit := outlet_normal_fits_departure i X (hHeight i) hAxis hReflected hOutputHeight (S.commonNative i)
  have hFA : X.frame.frame.axis = 0 := X.frame_axis.trans hAxis
  have hOldSub : old.finsetCells ⊆ localArena mesh T q y start height i := by
    intro u hu
    rw [show old = tailPrismBox (start i) (height i) (square mesh (q i)) from rfl, ← tailPrismCells_box] at hu
    obtain ⟨hl, hh, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh,
      piece_subset_cells mesh (T i) (q i) (y i) 2 (target_mem mesh (T i) (q i) (y i) hp)⟩
  have hOmit : Disjoint (arena mesh T q y start height level length left right spineY \
      Finset.univ.biUnion (localArena mesh T q y start height)) old.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu ho
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hOldSub ho⟩)
  have hOldPos (j : Fin 3) : old.lower j < old.upper j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · change start i < start i + (height i : ℤ)
      have hp := Int.natCast_pos.mpr (hHeight i)
      omega
    · change q i j < q i j + (mesh : ℤ)
      have hp := Int.natCast_pos.mpr mesh.pos
      omega
  have hClose : A.closedFace mark 0 X.reflected := by
    apply A.closedFace_of_full_obstacle hFat mark old 0 X.reflected hOmit hOldPos
    · intro j hj
      rw [hCell]
      fin_cases j
      · exact (hj rfl).elim
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨le_rfl, le_rfl⟩
    · rw [hCell]
      have hh := hFit.2.2.1
      cases hb : X.reflected <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hh ⊢ <;> exact hh
  apply X.packet.exists_closedFaceWindowInventory X.frame ha A mark X.reflected hGap
  · change (A.cell mark).lower X.frame.frame.axis ≤ X.receivingBox.lower X.frame.frame.axis ∧
      X.receivingBox.upper X.frame.frame.axis ≤ (A.cell mark).upper X.frame.frame.axis
    rw [hFA, hCell]
    exact ⟨hFit.1, hFit.2.1⟩
  · intro j hj
    rw [hFA] at hj
    rw [hCell]
    fin_cases j
    · exact (hj rfl).elim
    · exact hFrame 0
    · exact hFrame 1
  · change X.frame.frame.level = if X.reflected then X.receivingBox.upper X.frame.frame.axis else X.receivingBox.lower X.frame.frame.axis
    rw [X.frame_level, hFA, hAxis]
    cases hb : X.reflected <;> simp [hb, ExteriorReceiver.receivingBox, hAxis, branchEnclosure,
      HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, tailPrismBox]
  · change if X.reflected then X.receivingBox.upper X.frame.frame.axis = (A.cell mark).upper X.frame.frame.axis
      else X.receivingBox.lower X.frame.frame.axis = (A.cell mark).lower X.frame.frame.axis
    rw [hFA, hCell]
    exact hFit.2.2.2
  · simpa only [hFA] using hClose
  · change X.receivingBox.lower X.frame.frame.axis < X.receivingBox.upper X.frame.frame.axis
    rw [hFA]
    have hh := Int.natCast_pos.mpr X.height_pos
    cases hb : X.reflected <;> simp [ExteriorReceiver.receivingBox, hAxis, hb,
      HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab] <;> omega


end ContinuousRectangleTilings.PrivateWrapper

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition

theorem TwoAxisCondition.exists_privateCollectorBulk_edges_three {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a N K : ℕ, minimum ≤ a → ∃ fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ (mesh : ℕ+) (packetGap : ℕ), fat ≤ mesh → clear ≤ packetGap →
      ∀ {κ ι : Type} [Fintype κ] {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
        {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
        {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {rodCount width gap margin length : ℕ}
        {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (_S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
          N rodCount mesh width mesh gap margin length q y level spineY)
        (X : ∀ i, ExteriorReceiver P M a K packetGap (PrivateWrapper.branchEnclosure mesh T q y start height i)),
      ∀ left right : ℤ, (mesh : ℤ) ≤ right - left →
      (∀ i, left ≤ q i 0 ∧ q i 0 + (mesh : ℤ) ≤ right) →
      (∀ i, 0 < height i) → (mesh : ℕ) ≤ length → (mesh : ℕ) ≤ gap →
      (∀ i, (X i).axis = 0) → (∀ i, (X i).reflected = decide (level + (length : ℤ) ≤ start i)) →
      (∀ i, (X i).height ≤ gap) →
      (∀ i j, q i j ≤ (X i).frame.frame.box.lower j.succ ∧ (X i).frame.frame.box.upper j.succ ≤ q i j + (mesh : ℤ)) →
      let remainder := PrivateWrapper.arena mesh T q y start height level length
        left right spineY \
          Finset.univ.biUnion (PrivateWrapper.localArena mesh T q y start height)
      (∀ i, (X i).output ⊆ remainder) ∧
      (Pairwise fun i j => Disjoint (X i).output (X j).output) ∧
      (finiteRegionCharge P (remainder \ Finset.univ.biUnion (fun i => (X i).output)) = 0 →
        FiniteRegionTiling P (remainder \ Finset.univ.biUnion (fun i => (X i).output))) := by
  classical
  obtain ⟨D, hD, init⟩ := hP.exists_positiveMarkedFaceHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, init⟩ := init M hM hDM
  refine ⟨minimum, hMinimum, fun a N K ha => ?_⟩
  obtain ⟨fat, clear, hFat, hClear, fill⟩ := init (2 * N + 1) K (2 * (a * M))
  refine ⟨fat, clear, hFat, hClear, ?_⟩
  intro mesh packetGap hMesh hPacketGap κ ι _ J T R normal own start height B lower upper phase
    rodCount width gap margin length q y level spineY S X left right hSpineWidth hColumnRange hHeight hLength hGap hAxis hReflected hOutputHeight hFrame remainder
  have haPos : 0 < a := hMinimum.trans_le ha
  have hT (i : κ) (j : Fin 2) : (T i).lower j ≤ (T i).upper j := (S.sourceInside i j).2.1
  obtain ⟨A₀, mark, hMark, hCount, hCell⟩ := S.exists_remainderChart_edges left right hSpineWidth hColumnRange hT hLength hGap
  let A := A₀.lowerFat fat (Int.ofNat_le.mpr hMesh)
  choose H hLiteral hNested hWidths hHoleClear hSeparated using fun i =>
    S.outlet_inventory_in_privateCollector_edges left right hHeight A (Int.natCast_pos.mpr hFat) i (mark i) (hCell i)
      (X i) haPos (hAxis i) (hReflected i) (hOutputHeight i) hPacketGap (hFrame i)
  have hOutput (i : κ) : (X i).output ⊆ (A.cell (mark i)).finsetCells := by
    intro u hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ((hLiteral i).symm ▸ hu)
    exact (hNested i p).finsetCells_subset hp
  have hPair : Pairwise fun i j => Disjoint (X i).output (X j).output := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro u hi hj
    exact Set.disjoint_left.mp (A.disjoint (fun he => hij (hMark he)))
      (((A.cell (mark i)).mem_finsetCells_iff u).mp (hOutput i hi))
      (((A.cell (mark j)).mem_finsetCells_iff u).mp (hOutput j hj))
  refine ⟨fun i => (hOutput i).trans (A.cell_subset _), hPair, ?_⟩
  have hExact : (Finset.univ.biUnion fun i => Finset.univ.biUnion fun p => (H i p).finsetCells) =
      Finset.univ.biUnion (fun i => (X i).output) := Finset.biUnion_congr rfl (fun i _ => hLiteral i)
  have hFill := fill A mark (fun i => (X i).packet.count) H hMark hCount
    (fun i => (X i).packet.count_le) hNested
    (fun i p j => ⟨(Int.ofNat_le.mpr ha).trans (hWidths i p j).1,
      by simpa only [Nat.cast_mul] using (hWidths i p j).2⟩) hHoleClear hSeparated
  rw [hExact] at hFill
  exact hFill

theorem PrivateWrapper.SelectedPlacement.close_groupedNativeBranches_edges {κ ι : Type} [Fintype κ]
    {mesh : ℕ} {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
    {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
    {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N rodCount width gap margin length : ℕ}
    {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (_S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
      N rodCount mesh width mesh gap margin length q y level spineY)
    (left right : ℤ)
    {P : Finset (Box 3)} {M a K packetGap : ℕ}
    (X : ∀ i, ExteriorReceiver P M a K packetGap (PrivateWrapper.branchEnclosure mesh T q y start height i))
    (old : κ → Finset (Site 3))
    (hOld : ∀ i, old i ⊆ PrivateWrapper.localArena mesh T q y start height i)
    (hNative : ∀ i, FiniteRegionTiling P ((PrivateWrapper.localArena mesh T q y start height i \ old i) ∪ (X i).output)) :
    let arena := PrivateWrapper.arena mesh T q y start height level length left
      right spineY
    let native := Finset.univ.biUnion (PrivateWrapper.localArena mesh T q y start height)
    (∀ i, (X i).output ⊆ arena \ native) →
    (Pairwise fun i j => Disjoint (X i).output (X j).output) →
    (finiteRegionCharge P ((arena \ native) \ Finset.univ.biUnion (fun i => (X i).output)) = 0 →
      FiniteRegionTiling P ((arena \ native) \ Finset.univ.biUnion (fun i => (X i).output))) →
    finiteRegionCharge P (arena \ Finset.univ.biUnion old) = 0 →
    FiniteRegionTiling P (arena \ Finset.univ.biUnion old) := by
  classical
  intro arena native hOutput hPair hFill hWhole
  have hT (i : κ) (j : Fin 2) : (T i).lower j ≤ (T i).upper j := (_S.sourceInside i j).2.1
  have hResult := FiniteRegionTiling.close_nativePacketBulk (P := P) Finset.univ arena ∅
    (PrivateWrapper.localArena mesh T q y start height) old (fun i => (X i).output)
    (fun i _ => by
      rw [Finset.sdiff_empty]
      exact PrivateWrapper.local_subset_arena mesh T q y start height level length
        left right spineY hT _S.sourceX i)
    (fun i _ => hOld i) (fun i _ j _ hij => _S.local_disjoint hij)
    (fun i _ => by simpa only [Finset.empty_union] using hOutput i)
    (fun i _ j _ hij => hPair hij) (fun i _ => hNative i)
    (fun hz => by simpa only [Finset.empty_union] using hFill (by simpa only [Finset.empty_union] using hz))
    (by simpa only [Finset.empty_union] using hWhole)
  simpa only [Finset.empty_union] using hResult










end ContinuousRectangleTilings

end

/-! The private collector mesh can respect any previously chosen lateral
alignment, without altering the original packet period or baseline. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition

theorem TwoAxisCondition.exists_alignedPrivateCollector_edges_three_p2mProof_d6fbf6913f1f {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldCount oldBound : ℕ, ∃ _K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
      ∀ N : ℕ, ∀ alignment : ℕ+, ∃ mesh : ℕ+, (M : ℕ) ∣ (mesh : ℕ) ∧ (alignment : ℕ) ∣ (mesh : ℕ) ∧
      ∀ {κ ι : Type} [Fintype κ] {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
        {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
        {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {rodCount width gap margin length : ℕ}
        {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (_S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
          N rodCount mesh width mesh gap margin length q y level spineY),
      ∀ left right : ℤ, (mesh : ℤ) ≤ right - left →
      (∀ i, left ≤ q i 0 ∧ q i 0 + (mesh : ℤ) ≤ right) →
      (∀ i, (mesh : ℕ) ≤ height i) → (mesh : ℕ) ≤ length → (mesh : ℕ) ≤ gap →
      (∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
        (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j - (primitive mesh (T i) (q i) (y i) v).lower j) →
      ∀ (oldN : κ → ℕ) (old : ∀ i, Fin (oldN i) → HalfOpenLatticeBox 3),
      (∀ i, oldN i ≤ oldCount) → (∀ i p, (old i p).IsNestedIn (tailPrismBox (start i) (height i) (T i))) →
      (∀ i p j, (minimum : ℤ) ≤ (old i p).upper j - (old i p).lower j ∧
        (old i p).upper j - (old i p).lower j ≤ (oldBound : ℤ)) →
      (∀ i p, (old i p).lower 0 = start i ∨ (oldClear : ℤ) ≤ (old i p).lower 0 - start i) →
      (∀ i p, (old i p).upper 0 = start i + (height i : ℤ) ∨
        (oldClear : ℤ) ≤ start i + (height i : ℤ) - (old i p).upper 0) →
      (∀ i p j, (oldClear : ℤ) ≤ (old i p).lower j.succ - (T i).lower j ∧
        (oldClear : ℤ) ≤ (T i).upper j - (old i p).upper j.succ) →
      (∀ i, Pairwise fun p r => (old i p).SeparatedBy (old i r) (oldClear : ℤ)) →
      let arena := PrivateWrapper.arena mesh T q y start height level length
        left right spineY
      let holes := Finset.univ.biUnion fun i => Finset.univ.biUnion fun p => (old i p).finsetCells
      finiteRegionCharge P (arena \ holes) = 0 → FiniteRegionTiling P (arena \ holes) := by
  classical
  obtain ⟨Dn, hDn, nativeInit⟩ := hP.exists_oneSidedNativeOutlets_three
  obtain ⟨Db, hDb, bulkInit⟩ := hP.exists_privateCollectorBulk_edges_three
  refine ⟨Dn + Db + 1, by omega, fun M hM hDM => ?_⟩
  obtain ⟨mn, hmn, nativeInit⟩ := nativeInit M hM (by omega)
  obtain ⟨mb, hmb, bulkInit⟩ := bulkInit M hM (by omega)
  let minimum := mn + mb + 1
  refine ⟨minimum, by dsimp [minimum]; omega, fun a ha haM oldCount oldBound => ?_⟩
  have han : mn ≤ a := by dsimp [minimum] at ha; omega
  have hab : mb ≤ a := by dsimp [minimum] at ha; omega
  obtain ⟨K, oldFat, oldClear, hOldFat, hOldClear, nativeInit⟩ := nativeInit a han haM oldCount oldBound
  refine ⟨K, oldFat, oldClear, hOldFat, hOldClear, fun N alignment => ?_⟩
  obtain ⟨bulkFat, bulkClear, hBulkFat, hBulkClear, bulkInit⟩ := bulkInit a N K hab
  let packetGap := oldClear + bulkClear + 1
  let packetHeight := a * (M : ℕ) + packetGap
  let span := 2 * (a * (M : ℕ) + packetGap) + 2 * packetGap + K * (a * (M : ℕ) + M + packetGap)
  let size := oldFat + bulkFat + packetHeight + span + 1
  let meshNat := (M : ℕ) * ((alignment : ℕ) * (size + 1))
  have hAlignSize : size + 1 ≤ (alignment : ℕ) * (size + 1) := Nat.le_mul_of_pos_left _ alignment.pos
  have hSize : size ≤ meshNat := (Nat.le_succ size).trans
    (hAlignSize.trans (Nat.le_mul_of_pos_left _ M.pos))
  have hMeshPos : 0 < meshNat := Nat.mul_pos M.pos (Nat.mul_pos alignment.pos (Nat.succ_pos _))
  let mesh : ℕ+ := ⟨meshNat, hMeshPos⟩
  have hOldFatMesh : oldFat ≤ (mesh : ℕ) := by change oldFat ≤ meshNat; dsimp [size] at hSize; omega
  have hBulkFatMesh : bulkFat ≤ (mesh : ℕ) := by change bulkFat ≤ meshNat; dsimp [size] at hSize; omega
  have hPacketMesh : packetHeight ≤ (mesh : ℕ) := by change packetHeight ≤ meshNat; dsimp [size] at hSize; omega
  have hSpanMesh : span ≤ (mesh : ℕ) := by change span ≤ meshNat; dsimp [size] at hSize; omega
  have hOldGap : oldClear ≤ packetGap := by dsimp [packetGap]; omega
  have hBulkGap : bulkClear ≤ packetGap := by dsimp [packetGap]; omega
  refine ⟨mesh, dvd_mul_right (M : ℕ) ((alignment : ℕ) * (size + 1)), ?_, ?_⟩
  · change (alignment : ℕ) ∣ (M : ℕ) * ((alignment : ℕ) * (size + 1))
    exact ⟨(M : ℕ) * (size + 1), by ring⟩
  intro κ ι _ J T R normal own start height B lower upper phase rodCount width gap margin length
    q y level spineY S left right hSpineWidth hColumnRange hHeight hLength hGap hLive oldN old hCount hNested hOldWidth hLower hUpper hLateral hSep
    arena holes hWhole
  have hPositiveHeight (i : κ) : 0 < height i := mesh.pos.trans_le (hHeight i)
  have hSourceClear (i : κ) : (T i).upper 0 + (mesh : ℤ) ≤ q i 0 ∨
      q i 0 + (mesh : ℤ) + mesh ≤ (T i).lower 0 := by
    have hh := S.native.terminalClear i (Finset.mem_univ _) i (Finset.mem_univ _) 0
    have hg := Int.ofNat_le.mpr hGap
    rcases hh with hh | hh
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  choose X hX using fun i : κ => nativeInit packetGap packetHeight mesh hOldGap le_rfl hOldFatMesh hSpanMesh
    (T i) (q i) (y i) (start i) (height i) (hHeight i) (S.sourceFat i) (hSourceClear i) (hLive i)
    (oldN i) (old i) (hCount i) (hNested i)
    (fun p j => ⟨(Int.ofNat_le.mpr (show mn ≤ minimum by dsimp [minimum]; omega)).trans (hOldWidth i p j).1,
      (hOldWidth i p j).2⟩) (hLower i) (hUpper i) (hLateral i) (hSep i)
    (decide (level + (length : ℤ) ≤ start i))
  have hOutputHeight (i : κ) : (X i).height ≤ gap := by
    rw [(hX i).2.2.2.1]
    exact hPacketMesh.trans hGap
  obtain ⟨hOutput, hOutputPair, hBulk⟩ := bulkInit mesh packetGap hBulkFatMesh hBulkGap S X left right hSpineWidth hColumnRange
    hPositiveHeight hLength hGap (fun i => (hX i).2.1) (fun i => (hX i).2.2.1)
    hOutputHeight (fun i => (hX i).2.2.2.2.1)
  have hOldSub (i : κ) : (Finset.univ.biUnion fun p => (old i p).finsetCells) ⊆
      PrivateWrapper.localArena mesh T q y start height i := by
    intro u hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    have hn := (hNested i p).finsetCells_subset hp
    rw [← tailPrismCells_box] at hn
    obtain ⟨hl, hh, ht⟩ := (mem_tailPrismCells _ _ _ u).mp hn
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh,
      piece_subset_cells mesh (T i) (q i) (y i) 0 (source_mem mesh (T i) (y i) ht)⟩
  exact S.close_groupedNativeBranches_edges left right X (fun i => Finset.univ.biUnion fun p => (old i p).finsetCells)
    hOldSub (fun i => (hX i).2.2.2.2.2.1) hOutput hOutputPair hBulk hWhole

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_alignedPrivateCollector_edges_three_p2mProof_d6fbf6913f1f := @ContinuousRectangleTilings.TwoAxisCondition.exists_alignedPrivateCollector_edges_three_p2mProof_d6fbf6913f1f
