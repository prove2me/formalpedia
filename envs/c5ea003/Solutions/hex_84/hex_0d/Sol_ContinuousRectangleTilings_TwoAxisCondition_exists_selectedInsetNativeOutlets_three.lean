-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_selectedInsetNativeOutlets_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:26:09.826317+00:00
-- url     : https://prove2.me/submissions/36b51a0f-b863-4116-80fc-5c918a905ebb

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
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
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_32.hex_1c.Def_RectangleTilingsNativeCapAnnulus
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_39.hex_0a.Def_RectangleTilingsInsetNativeCornerWindows
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_07.hex_61.Def_RectangleTilingsPhysicalWindowOutlet
import Definitions.hex_40.hex_2a.Def_RectangleTilingsBilateralCapNodes
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_99.hex_ba.Def_RectangleTilingsBoundaryReceiverTemplates
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_29.hex_0e.Def_RectangleTilingsPrivateColumnDeparture
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
import Definitions.hex_3b.hex_b0.Def_RectangleTilingsMarkedNativeEscapes
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_a2.hex_76.Def_RectangleTilingsCombPlacement
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Theorems.hex_27.hex_df.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positivePhysicalWindowOutlet_three
import Theorems.hex_44.hex_26.Thm_ContinuousRectangleTilings_exists_nativeAnnulusChart_arbitrary_enclosure
import Theorems.hex_b4.hex_42.Thm_ContinuousRectangleTilings_TerminalEscapePartition_primitive_disjoint
import Theorems.hex_b0.hex_44.Thm_ContinuousRectangleTilings_exists_partitionFatChart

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

/-! Literal exterior rays for the boundary-attached three-box escape. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes







theorem hull_contains (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    cells a T q y ⊆ (hull a T q y).finsetCells := by
  intro u hu
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
  have hh := ((piece a T q y k).mem_finsetCells_iff u).mp hk
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases k <;> fin_cases j
  · exact ⟨(min_le_left _ _).trans (hh 0).1, (hh 0).2.trans_le (le_max_left _ _)⟩
  · have h0 := (hh 1).1
    have h1 := (hh 1).2
    change min (T.lower 1) y ≤ u 1 at h0
    change u 1 < max (T.upper 1) (y + a) at h1
    change min (min (T.lower 1) (q 1)) y ≤ u 1 ∧ u 1 < max (max (T.upper 1) (q 1 + a)) (y + a)
    constructor
    · exact (min_le_min (min_le_left _ _) le_rfl).trans h0
    · exact h1.trans_le (max_le_max (le_max_left _ _) le_rfl)
  · exact hh 0
  · have hl := min_le_right (min (T.lower 1) (q 1)) y
    have hu := le_max_right (max (T.upper 1) (q 1 + a)) (y + a)
    have h0 := (hh 1).1
    have h1 := (hh 1).2
    change y ≤ u 1 at h0
    change u 1 < y + a at h1
    exact ⟨hl.trans h0, h1.trans_le hu⟩
  · exact ⟨(min_le_right _ _).trans (hh 0).1, (hh 0).2.trans_le (le_max_right _ _)⟩
  · have h0 := (hh 1).1
    have h1 := (hh 1).2
    change min (q 1) y ≤ u 1 at h0
    change u 1 < max (q 1) y + a at h1
    rw [← max_add_add_right] at h1
    change min (min (T.lower 1) (q 1)) y ≤ u 1 ∧ u 1 < max (max (T.upper 1) (q 1 + a)) (y + a)
    exact ⟨(min_le_min (min_le_right _ _) le_rfl).trans h0,
      h1.trans_le (max_le_max (le_max_right _ _) le_rfl)⟩

theorem hull_nested (a : ℕ) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (ha : 0 < a) (hT : T.IsNestedIn B) (hQ : ∀ j, B.lower j ≤ q j ∧ q j + (a : ℤ) ≤ B.upper j)
    (hy : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1) : (hull a T q y).IsNestedIn B := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  intro j
  fin_cases j
  · change B.lower 0 ≤ min (T.lower 0) (q 0) ∧
      min (T.lower 0) (q 0) ≤ max (T.upper 0) (q 0 + a) ∧ max (T.upper 0) (q 0 + a) ≤ B.upper 0
    refine ⟨le_min (hT 0).1 (hQ 0).1, ?_, max_le (hT 0).2.2 (hQ 0).2⟩
    exact (min_le_left _ _).trans ((hT 0).2.1.trans (le_max_left _ _))
  · change B.lower 1 ≤ min (min (T.lower 1) (q 1)) y ∧
      min (min (T.lower 1) (q 1)) y ≤ max (max (T.upper 1) (q 1 + a)) (y + a) ∧
      max (max (T.upper 1) (q 1 + a)) (y + a) ≤ B.upper 1
    refine ⟨le_min (le_min (hT 1).1 (hQ 1).1) hy.1, ?_,
      max_le (max_le (hT 1).2.2 (hQ 1).2) hy.2⟩
    exact (min_le_left _ _).trans ((min_le_left _ _).trans
      ((hT 1).2.1.trans ((le_max_left _ _).trans (le_max_left _ _))))





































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

/-! A fat endpoint grid for actual source cuts, phased private columns and the opposite spine endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

theorem regularIntervalCut_gap_of_lt (start : ℤ) (N C l r : ℕ) (hC : 0 < C)
    (hl : l ≤ N / C) (hr : r ≤ N / C)
    (hLt : regularIntervalCut start N C l < regularIntervalCut start N C r) :
    (C : ℤ) ≤ regularIntervalCut start N C r - regularIntervalCut start N C l := by
  have hMono := (regularIntervalCut_strictMonoOn start N C hC).monotoneOn
  have hlr : l < r := by
    by_contra! hle
    exact (not_lt_of_ge (hMono hr hl hle)) hLt
  have hWidth := (regularIntervalCut_width start N C l hC (hlr.trans_le hr)).1
  have hStep := hMono (by omega : l + 1 ≤ N / C) hr (by omega : l + 1 ≤ r)
  omega

namespace PrivateWrapper





end PrivateWrapper
end ContinuousRectangleTilings

end

/-! Interior phased endpoints are actual cuts of the clipped regular grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem regularIntervalCut_modEq_of_lt (start : ℤ) (N C k : ℕ) (hk : k < N / C) :
    regularIntervalCut start N C k ≡ start [ZMOD (C : ℤ)] := by
  rw [regularIntervalCut, if_pos hk]
  have hp : ((k * C : ℕ) : ℤ) ≡ 0 [ZMOD (C : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (dvd_mul_left C k))
  simpa only [add_zero] using (Int.ModEq.refl start).add hp

theorem regularIntervalCut_exists_of_phase (start x : ℤ) (N C : ℕ) (hC : 0 < C)
    (hPhase : x ≡ start [ZMOD (C : ℤ)]) (hLower : start ≤ x)
    (hUpper : x + (C : ℤ) ≤ start + N) :
    ∃ k ≤ N / C, x = regularIntervalCut start N C k := by
  have hPos : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  have hd : (C : ℤ) ∣ x - start := Int.modEq_zero_iff_dvd.mp
    (by simpa only [sub_self] using hPhase.sub (Int.ModEq.refl start))
  obtain ⟨q, hq⟩ := hd
  have hqNonneg : 0 ≤ q := by
    by_contra! hn
    have hm := mul_neg_of_pos_of_neg hPos hn
    omega
  have hqCast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hqNonneg
  have hMul : (q.toNat + 1) * C ≤ N := by
    apply Int.ofNat_le.mp
    push_cast
    rw [hqCast]
    nlinarith
  have hIndex : q.toNat < N / C := by
    have hh := (Nat.le_div_iff_mul_le hC).mpr hMul
    omega
  refine ⟨q.toNat, hIndex.le, ?_⟩
  rw [regularIntervalCut, if_pos hIndex]
  push_cast
  rw [hqCast, mul_comm]
  omega

theorem regularIntervalCut_window_endpoints (start x : ℤ) (N C : ℕ) (hC : 0 < C)
    (hPhase : x ≡ start [ZMOD (C : ℤ)]) (hLower : start ≤ x)
    (hUpper : x + 2 * (C : ℤ) ≤ start + N) :
    (∃ k ≤ N / C, x = regularIntervalCut start N C k) ∧
      ∃ k ≤ N / C, x + (C : ℤ) = regularIntervalCut start N C k := by
  have hPeriod : (C : ℤ) ≡ 0 [ZMOD (C : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hNextPhase : x + (C : ℤ) ≡ start [ZMOD (C : ℤ)] := by simpa only [add_zero] using hPhase.add hPeriod
  exact ⟨regularIntervalCut_exists_of_phase start x N C hC hPhase hLower (by omega),
    regularIntervalCut_exists_of_phase start (x + C) N C hC hNextPhase (by omega) (by omega)⟩

theorem HasRegularEndpoints.lower_modEq {d C : ℕ} {ambient source : HalfOpenLatticeBox d}
    (h : HasRegularEndpoints ambient C source) (hC : 0 < C)
    (hPositive : ∀ j, source.lower j < source.upper j) (j : Fin d) :
    source.lower j ≡ ambient.lower j [ZMOD (C : ℤ)] := by
  obtain ⟨l, hl, r, hr, hL, hU⟩ := h j
  have hLt : regularIntervalCut (ambient.lower j) (regularBoxWidth ambient j) C l <
      regularIntervalCut (ambient.lower j) (regularBoxWidth ambient j) C r := by rw [← hL, ← hU]; exact hPositive j
  have hlr : l < r := by
    by_contra! hn
    have hm := (regularIntervalCut_strictMonoOn (ambient.lower j) (regularBoxWidth ambient j) C hC).monotoneOn hr hl hn
    omega
  rw [hL]
  exact regularIntervalCut_modEq_of_lt _ _ _ _ (hlr.trans_le hr)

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

/-! Discover actual regular-grid labels for selected native columns and escape bands. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K mesh width gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : SelectedPlacement J T R normal own start height B lower upper phase N K mesh width mesh gap margin length q y level spineY)

include S

theorem SelectedPlacement.source_lower_phase
    (hRegular : ∀ i, HasRegularEndpoints B mesh (T i)) (i : κ) (j : Fin 2) :
    (T i).lower j ≡ B.lower j [ZMOD (mesh : ℤ)] := by
  apply (hRegular i).lower_modEq S.periodPositive
  intro k
  have hh := S.sourceFat i k
  have hp : (0 : ℤ) < mesh := Int.natCast_pos.mpr S.periodPositive
  omega

theorem SelectedPlacement.q_regular_cut_labels
    (hRegular : ∀ i, HasRegularEndpoints B mesh (T i)) (hMargin : mesh ≤ margin)
    (i : κ) (j : Fin 2) :
    (∃ k ≤ regularBoxWidth B j / mesh, q i j = regularIntervalCut (B.lower j) (regularBoxWidth B j) mesh k) ∧
      ∃ k ≤ regularBoxWidth B j / mesh, q i j + (mesh : ℤ) = regularIntervalCut (B.lower j) (regularBoxWidth B j) mesh k := by
  have hBounds := S.native.columns i (Finset.mem_univ _) j
  have hm : (mesh : ℤ) ≤ margin := Int.ofNat_le.mpr hMargin
  have hB (k : Fin 2) : (mesh : ℤ) ≤ B.upper k - B.lower k := by
    have hh := S.columnRoom k
    have hn : (0 : ℤ) ≤ PrivateColumnPlacement.lookupWidth N (N + K) mesh width mesh gap := Int.natCast_nonneg _
    omega
  apply regularIntervalCut_window_endpoints (B.lower j) (q i j) (regularBoxWidth B j) mesh S.periodPositive
    (hBounds.2.2.2.trans (S.source_lower_phase hRegular i j))
  · omega
  · rw [regularBoxWidth_cast B mesh hB j]
    omega

theorem SelectedPlacement.y_regular_cut_labels
    (hRegular : ∀ i, HasRegularEndpoints B mesh (T i))
    (hUpper : ∀ i, y i + 2 * (mesh : ℤ) ≤ B.upper 1) (i : κ) :
    (∃ k ≤ regularBoxWidth B 1 / mesh, y i = regularIntervalCut (B.lower 1) (regularBoxWidth B 1) mesh k) ∧
      ∃ k ≤ regularBoxWidth B 1 / mesh, y i + (mesh : ℤ) = regularIntervalCut (B.lower 1) (regularBoxWidth B 1) mesh k := by
  have hLower : B.lower 1 ≤ y i := (S.native.escape.inside i (Finset.mem_univ _) 1 1).1
  have hB (k : Fin 2) : (mesh : ℤ) ≤ B.upper k - B.lower k := by
    have hh := S.columnRoom k
    have hn : (0 : ℤ) ≤ PrivateColumnPlacement.lookupWidth N (N + K) mesh width mesh gap := Int.natCast_nonneg _
    have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
    omega
  apply regularIntervalCut_window_endpoints (B.lower 1) (y i) (regularBoxWidth B 1) mesh S.periodPositive
    ((S.native.escape.phase i (Finset.mem_univ _)).trans (S.source_lower_phase hRegular i 1)) hLower
  rw [regularBoxWidth_cast B mesh hB 1]
  have hh := hUpper i
  omega



end ContinuousRectangleTilings.PrivateWrapper

end

/-! Every actual native primitive has endpoints in the common regular grid. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings



theorem regularCutAt_min {d C : ℕ} {ambient : HalfOpenLatticeBox d} {j : Fin d} {x y : ℤ}
    (hx : RegularCutAt ambient C j x) (hy : RegularCutAt ambient C j y) : RegularCutAt ambient C j (min x y) := by
  rcases le_total x y with hh | hh
  · simpa only [min_eq_left hh] using hx
  · simpa only [min_eq_right hh] using hy

theorem regularCutAt_max {d C : ℕ} {ambient : HalfOpenLatticeBox d} {j : Fin d} {x y : ℤ}
    (hx : RegularCutAt ambient C j x) (hy : RegularCutAt ambient C j y) : RegularCutAt ambient C j (max x y) := by
  rcases le_total x y with hh | hh
  · simpa only [max_eq_right hh] using hy
  · simpa only [max_eq_left hh] using hx

theorem HasRegularEndpoints.of_cutAt {d C : ℕ} {ambient box : HalfOpenLatticeBox d}
    (hLower : ∀ j, RegularCutAt ambient C j (box.lower j))
    (hUpper : ∀ j, RegularCutAt ambient C j (box.upper j)) : HasRegularEndpoints ambient C box := by
  intro j
  obtain ⟨l, hl, hL⟩ := hLower j
  obtain ⟨r, hr, hU⟩ := hUpper j
  exact ⟨l, hl, r, hr, hL, hU⟩

theorem TerminalEscapePartition.primitive_regularEndpoints
    {ambient T : HalfOpenLatticeBox 2} {C a : ℕ} {q : Site 2} {y : ℤ}
    (hT : HasRegularEndpoints ambient C T)
    (hQ : ∀ j, RegularCutAt ambient C j (q j) ∧ RegularCutAt ambient C j (q j + (a : ℤ)))
    (hY : RegularCutAt ambient C 1 y ∧ RegularCutAt ambient C 1 (y + (a : ℤ)))
    (index : TerminalEscapePartition.Index) :
    HasRegularEndpoints ambient C (TerminalEscapePartition.primitive a T q y index) := by
  have hTL (j) : RegularCutAt ambient C j (T.lower j) := by obtain ⟨l, hl, _, _, hL, _⟩ := hT j; exact ⟨l, hl, hL⟩
  have hTU (j) : RegularCutAt ambient C j (T.upper j) := by obtain ⟨_, _, r, hr, _, hU⟩ := hT j; exact ⟨r, hr, hU⟩
  have hQL (j) := (hQ j).1
  have hQU (j) := (hQ j).2
  obtain ⟨hYL, hYU⟩ := hY
  have hMaxQA : RegularCutAt ambient C 1 (max (q 1) y + (a : ℤ)) := by
    rw [← max_add_add_right]
    exact regularCutAt_max (hQU 1) hYU
  apply HasRegularEndpoints.of_cutAt
  all_goals
    intro j
    cases index with
    | inl k =>
      fin_cases k <;> fin_cases j <;>
        dsimp only [TerminalEscapePartition.primitive, TerminalEscapePartition.sourcePart,
          TerminalEscapePartition.verticalPart, TerminalEscapePartition.rectangle] <;>
        aesop (add safe apply [regularCutAt_min, regularCutAt_max])
    | inr rest =>
      cases rest with
      | inl k =>
        fin_cases k <;> fin_cases j <;>
          dsimp only [TerminalEscapePartition.primitive, TerminalEscapePartition.targetPart,
            TerminalEscapePartition.verticalPart, TerminalEscapePartition.rectangle] <;>
          aesop (add safe apply [regularCutAt_min, regularCutAt_max])
      | inr z =>
        fin_cases j <;>
          simp only [TerminalEscapePartition.primitive, Sum.elim_inr, TerminalEscapePartition.corridor]
        all_goals
          split_ifs <;> dsimp only [TerminalEscapePartition.rectangle] <;>
            aesop (add safe apply [regularCutAt_min, regularCutAt_max])



end ContinuousRectangleTilings

end

/-! Literal cap intersections of selected whole stationary fingers. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

variable {κ : Type} {mesh bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)

include G

theorem RawWholeFingerGeometry.source_height_cast (i : κ) :
    (nativeRoomHeight room i : ℤ) = (room i).upper 0 - (room i).lower 0 :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (G.inside i 0).2.1)









end ContinuousRectangleTilings

end

/-! Nonempty local escape pieces stay fat at an unaligned outer boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

theorem HasRegularEndpoints.endpoint_phases {d C : ℕ} {B R : HalfOpenLatticeBox d}
    (h : HasRegularEndpoints B C R) (hC : 0 < C)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hR : ∀ j, R.lower j < R.upper j) :
    ∀ j, R.lower j ≡ B.lower j [ZMOD (C : ℤ)] ∧
      (R.upper j = B.upper j ∨ R.upper j ≡ B.lower j [ZMOD (C : ℤ)]) := by
  intro j
  obtain ⟨l, hl, r, hr, hL, hU⟩ := h j
  have hlt : l < r := by
    by_contra! hle
    have hh := (regularIntervalCut_strictMonoOn (B.lower j) (regularBoxWidth B j) C hC).monotoneOn hr hl hle
    rw [← hL, ← hU] at hh
    have hp := hR j
    omega
  have hPhase (k : ℕ) (hk : k < regularBoxWidth B j / C) :
      regularIntervalCut (B.lower j) (regularBoxWidth B j) C k ≡ B.lower j [ZMOD (C : ℤ)] := by
    rw [regularIntervalCut, if_pos hk]
    apply Int.modEq_iff_dvd.mpr
    have hd : (C : ℤ) ∣ ((k * C : ℕ) : ℤ) := by exact_mod_cast Nat.dvd_mul_left C k
    simpa only [sub_add_cancel_left, neg_add_cancel_left] using hd.neg_right
  refine ⟨hL ▸ hPhase l (hlt.trans_le hr), ?_⟩
  by_cases he : r = regularBoxWidth B j / C
  · left
    rw [hU, he, regularIntervalCut_end, regularBoxWidth_cast B C hB j]
    omega
  · exact Or.inr (hU ▸ hPhase r (lt_of_le_of_ne hr he))

namespace TerminalEscapePartition

open TerminalEscapes SparseDetours

theorem live_fat_of_clipped_upper (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y top : ℤ)
    (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hUpper : T.upper 1 = top ∨ T.upper 1 ≡ T.lower 1 [ZMOD (a : ℤ)])
    (hYInside : y + (a : ℤ) ≤ top)
    (hQ : ∀ j, q j ≡ T.lower j [ZMOD (a : ℤ)])
    (hy : y ≡ T.lower 1 [ZMOD (a : ℤ)])
    (hX : T.upper 0 + (a : ℤ) ≤ q 0 ∨ q 0 + (a : ℤ) + a ≤ T.lower 0) :
    ∀ i ∈ live a T q y, ∀ j, (a : ℤ) ≤ (primitive a T q y i).upper j -
      (primitive a T q y i).lower j := by
  intro i hi j
  have hPos := (mem_live _ _ _ _ _).mp hi j
  have hFat0 := hFat 0
  have hTargetPhase : q 1 ≡ y [ZMOD (a : ℤ)] := (hQ 1).trans hy.symm
  cases i with
  | inl k =>
    fin_cases k
    · fin_cases j
      · exact hFat 0
      · exact hFat 1
    · fin_cases j
      · exact hFat 0
      · change (a : ℤ) ≤ T.lower 1 - min (T.lower 1) y
        change min (T.lower 1) y < T.lower 1 at hPos
        have hyl : y < T.lower 1 := by omega
        rw [min_eq_right hyl.le]
        exact Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.mp hy)
    · fin_cases j
      · exact hFat 0
      · change (a : ℤ) ≤ max (T.upper 1) (y + (a : ℤ)) - T.upper 1
        change T.upper 1 < max (T.upper 1) (y + (a : ℤ)) at hPos
        have hly : T.upper 1 < y + (a : ℤ) := by omega
        rw [max_eq_right hly.le]
        rcases hUpper with he | hp
        · omega
        · have hyA : y + (a : ℤ) ≡ T.lower 1 [ZMOD (a : ℤ)] := by
            simpa only [add_zero] using hy.add (Int.modEq_zero_iff_dvd.mpr (dvd_refl (a : ℤ)))
          exact Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.mp (hp.trans hyA.symm))
  | inr i =>
    cases i with
    | inl k =>
      fin_cases k <;> fin_cases j
      · change (a : ℤ) ≤ q 0 + a - q 0
        omega
      · change (a : ℤ) ≤ q 1 + a - q 1
        omega
      · change (a : ℤ) ≤ q 0 + a - q 0
        omega
      · change (a : ℤ) ≤ q 1 - min (q 1) y
        change min (q 1) y < q 1 at hPos
        have hh : y < q 1 := by omega
        rw [min_eq_right hh.le]
        exact Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.mp hTargetPhase.symm)
      · change (a : ℤ) ≤ q 0 + a - q 0
        omega
      · change (a : ℤ) ≤ max (q 1 + (a : ℤ)) (y + a) - (q 1 + a)
        change q 1 + (a : ℤ) < max (q 1 + a) (y + a) at hPos
        have hh : q 1 < y := by omega
        rw [max_eq_right (by omega)]
        have hd := Int.modEq_iff_dvd.mp hTargetPhase
        exact Int.le_of_dvd (by omega) (by simpa only [add_sub_add_right_eq_sub] using hd)
    | inr i =>
      cases i
      fin_cases j
      · by_cases hx : T.upper 0 ≤ q 0
        · change (a : ℤ) ≤ (corridor a T q y).upper 0 - (corridor a T q y).lower 0
          simp only [corridor, if_pos hx, rectangle, Matrix.cons_val_zero]
          rcases hX with hX | hX <;> omega
        · change (a : ℤ) ≤ (corridor a T q y).upper 0 - (corridor a T q y).lower 0
          simp only [corridor, if_neg hx, rectangle, Matrix.cons_val_zero]
          rcases hX with hX | hX <;> omega
      · change (a : ℤ) ≤ (corridor a T q y).upper 1 - (corridor a T q y).lower 1
        by_cases hx : T.upper 0 ≤ q 0 <;>
          simp only [corridor, hx, if_true, if_false, rectangle, Matrix.cons_val_one, Matrix.cons_val_zero] <;> omega

end TerminalEscapePartition

theorem RawWholeFingerGeometry.selected_native_live_fat {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
      N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)
    (hGap : (mesh : ℕ) ≤ gap) (i : κ) :
    ∀ v ∈ TerminalEscapePartition.live mesh (nativeRoomBase room i) (q i) (y i), ∀ j,
      (mesh : ℤ) ≤ (TerminalEscapePartition.primitive mesh (nativeRoomBase room i) (q i) (y i) v).upper j -
        (TerminalEscapePartition.primitive mesh (nativeRoomBase room i) (q i) (y i) v).lower j := by
  have hB (j : Fin 2) : (mesh : ℤ) ≤ (RodPrivateColumns.transverse ambient).upper j -
      (RodPrivateColumns.transverse ambient).lower j := by
    have hi := G.inside i j.succ
    have hf := G.fat i j.succ
    change (mesh : ℤ) ≤ ambient.upper j.succ - ambient.lower j.succ
    omega
  have hEndpoint := (G.lateralEndpoints i).endpoint_phases mesh.pos hB (fun j => by
    have hh := G.fat i j.succ
    have hp : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
    change (room i).lower j.succ < (room i).upper j.succ
    omega)
  apply TerminalEscapePartition.live_fat_of_clipped_upper mesh (nativeRoomBase room i) (q i) (y i)
    (ambient.upper 2) (fun j => G.fat i j.succ)
  · rcases (hEndpoint 1).2 with he | hp
    · exact Or.inl he
    · exact Or.inr (hp.trans (hEndpoint 1).1.symm)
  · have hh := S.native.escape.inside i (Finset.mem_univ _) 1 1
    change _ ∧ y i + (mesh : ℤ) ≤ ambient.upper 2 at hh
    exact hh.2
  · intro j
    exact (S.native.columns i (Finset.mem_univ _) j).2.2.2
  · exact S.native.escape.phase i (Finset.mem_univ _)
  · have hh := S.native.terminalClear i (Finset.mem_univ _) i (Finset.mem_univ _) 0
    change q i 0 + (mesh : ℤ) + gap ≤ (nativeRoomBase room i).lower 0 ∨
      (nativeRoomBase room i).upper 0 + (gap : ℤ) ≤ q i 0 at hh
    have hg := Int.ofNat_le.mpr hGap
    rcases hh with hh | hh
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

end ContinuousRectangleTilings

end

/-! Internal physical holes inherit legal chart clearance from selected rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.closedFace_of_ambient {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) (ambient : HalfOpenLatticeBox 3)
    (hInside : region ⊆ ambient.finsetCells) (v : Fin A.count) (axis : Fin 3) (upper : Bool)
    (hFace : if upper then (A.cell v).upper axis = ambient.upper axis
      else (A.cell v).lower axis = ambient.lower axis) : A.closedFace v axis upper := by
  intro w _
  have hPos (j : Fin 3) : (A.cell w).lower j < (A.cell w).upper j := by have hh := A.width w j; omega
  have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos ((A.cell_subset w).trans hInside) axis
  have hp := hPos axis
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace ⊢ <;> intro he <;> omega

theorem ExteriorFatChart.holeClear_of_ambient_margins {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) (ambient : HalfOpenLatticeBox 3)
    (hInside : region ⊆ ambient.finsetCells) (clearance : ℕ) (v : Fin A.count) (H : HalfOpenLatticeBox 3)
    (hLower : ∀ j, (H.lower j = (A.cell v).lower j ∧ (A.cell v).lower j = ambient.lower j) ∨
      (clearance : ℤ) ≤ H.lower j - (A.cell v).lower j)
    (hUpper : ∀ j, (H.upper j = (A.cell v).upper j ∧ (A.cell v).upper j = ambient.upper j) ∨
      (clearance : ℤ) ≤ (A.cell v).upper j - H.upper j) : A.HoleClear clearance v H := by
  intro j
  constructor
  · rcases hLower j with ⟨he, hB⟩ | hg
    · exact Or.inl ⟨he, A.closedFace_of_ambient hFat ambient hInside v j false hB⟩
    · exact Or.inr hg
  · rcases hUpper j with ⟨he, hB⟩ | hg
    · exact Or.inl ⟨he, A.closedFace_of_ambient hFat ambient hInside v j true hB⟩
    · exact Or.inr hg





end ContinuousRectangleTilings

end

/-! A cap annulus around one unchanged native escape has bounded complexity.
Its depth and emitting aperture do not depend on the number of native rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes









theorem RegularCutAt.gap {d C : ℕ} {B : HalfOpenLatticeBox d} {j : Fin d} {x y : ℤ}
    (hC : 0 < C) (hx : RegularCutAt B C j x) (hy : RegularCutAt B C j y)
    (hxy : x < y) : (C : ℤ) ≤ y - x := by
  obtain ⟨l, hl, rfl⟩ := hx
  obtain ⟨r, hr, rfl⟩ := hy
  exact regularIntervalCut_gap_of_lt _ _ _ _ _ hC hl hr hxy

theorem nativeCapLevels_normal (start : ℤ) (height mesh : ℕ)
    (T E : HalfOpenLatticeBox 2) (q : Site 2) (y x : ℤ) :
    x ∈ bentTrackChartLevels (tailPrismBox start height E)
      (nativeCapObstacle start height mesh T q y) 0 ↔ x = start ∨ x = start + height := by
  classical
  simp [bentTrackChartLevels, nativeCapObstacle, tailPrismBox]



theorem TerminalEscapePartition.primitive_endpoints_below_hull (mesh : ℕ)
    (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (k : TerminalEscapePartition.Index) (j : Fin 2) :
    (TerminalEscapePartition.primitive mesh T q y k).lower j ≤ (hull mesh T q y).upper j ∧
      (TerminalEscapePartition.primitive mesh T q y k).upper j ≤ (hull mesh T q y).upper j := by
  have h0 := hT 0
  have h1 := hT 1
  cases k with
  | inl k =>
    fin_cases k <;> fin_cases j <;>
      dsimp [TerminalEscapePartition.primitive, TerminalEscapePartition.sourcePart,
        TerminalEscapePartition.verticalPart, TerminalEscapePartition.rectangle, hull] <;> omega
  | inr k =>
    cases k with
    | inl k =>
      fin_cases k <;> fin_cases j <;>
        dsimp [TerminalEscapePartition.primitive, TerminalEscapePartition.targetPart,
          TerminalEscapePartition.verticalPart, TerminalEscapePartition.rectangle, hull] <;> omega
    | inr k =>
      fin_cases j <;>
        dsimp [TerminalEscapePartition.primitive, TerminalEscapePartition.corridor,
          TerminalEscapePartition.rectangle, hull] <;> split_ifs <;>
        dsimp [TerminalEscapePartition.rectangle] <;> omega



end ContinuousRectangleTilings

end

/-! The local cap annulus can emit at any available lateral corner,
including native rooms that have literal ambient wall contact. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes

theorem TerminalEscapePartition.primitive_endpoints_above_hull (mesh : ℕ)
    (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (k : TerminalEscapePartition.Index) (j : Fin 2) :
    (hull mesh T q y).lower j ≤ (TerminalEscapePartition.primitive mesh T q y k).lower j ∧
      (hull mesh T q y).lower j ≤ (TerminalEscapePartition.primitive mesh T q y k).upper j := by
  have h0 := hT 0
  have h1 := hT 1
  cases k with
  | inl k =>
    fin_cases k <;> fin_cases j <;>
      dsimp [TerminalEscapePartition.primitive, TerminalEscapePartition.sourcePart,
        TerminalEscapePartition.verticalPart, TerminalEscapePartition.rectangle, hull] <;> omega
  | inr k =>
    cases k with
    | inl k =>
      fin_cases k <;> fin_cases j <;>
        dsimp [TerminalEscapePartition.primitive, TerminalEscapePartition.targetPart,
          TerminalEscapePartition.verticalPart, TerminalEscapePartition.rectangle, hull] <;> omega
    | inr k =>
      fin_cases j <;>
        dsimp [TerminalEscapePartition.primitive, TerminalEscapePartition.corridor,
          TerminalEscapePartition.rectangle, hull] <;> split_ifs <;>
        dsimp [TerminalEscapePartition.rectangle] <;> omega



end ContinuousRectangleTilings

end

/-! A local native chart may have a different endpoint phase from its
late outer enclosure. Only the literal intervening gaps need be fat. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes

theorem nativeHull_regularEndpoints {B T : HalfOpenLatticeBox 2} {mesh : ℕ} {q : Site 2} {y : ℤ}
    (hT : HasRegularEndpoints B mesh T)
    (hQ : ∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ)))
    (hY : RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ))) :
    HasRegularEndpoints B mesh (hull mesh T q y) := by
  have hTL (j) : RegularCutAt B mesh j (T.lower j) := by obtain ⟨l, hl, _, _, hL, _⟩ := hT j; exact ⟨l, hl, hL⟩
  have hTU (j) : RegularCutAt B mesh j (T.upper j) := by obtain ⟨_, _, r, hr, _, hU⟩ := hT j; exact ⟨r, hr, hU⟩
  apply HasRegularEndpoints.of_cutAt
  · intro j
    fin_cases j
    · exact regularCutAt_min (hTL 0) (hQ 0).1
    · exact regularCutAt_min (regularCutAt_min (hTL 1) (hQ 1).1) hY.1
  · intro j
    fin_cases j
    · exact regularCutAt_max (hTU 0) (hQ 0).2
    · exact regularCutAt_max (regularCutAt_max (hTU 1) (hQ 1).2) hY.2

theorem regularLocalCuts_outer_gap {d mesh fat : ℕ} {B : HalfOpenLatticeBox d} {j : Fin d}
    (hMesh : 0 < mesh) (hFM : fat ≤ mesh) (el eu hl hu x z : ℤ)
    (hHL : RegularCutAt B mesh j hl) (hHU : RegularCutAt B mesh j hu)
    (hNest : el ≤ hl ∧ hl ≤ hu ∧ hu ≤ eu)
    (hLower : el = hl ∨ (fat : ℤ) ≤ hl - el) (hUpper : eu = hu ∨ (fat : ℤ) ≤ eu - hu)
    (hWidth : (fat : ℤ) ≤ eu - el)
    (hx : x = el ∨ x = eu ∨ (RegularCutAt B mesh j x ∧ hl ≤ x ∧ x ≤ hu))
    (hz : z = el ∨ z = eu ∨ (RegularCutAt B mesh j z ∧ hl ≤ z ∧ z ≤ hu))
    (hxz : x < z) : (fat : ℤ) ≤ z - x := by
  have hF : (fat : ℤ) ≤ mesh := Int.ofNat_le.mpr hFM
  rcases hx with rfl | rfl | ⟨hx, hxL, hxU⟩ <;>
    rcases hz with rfl | rfl | ⟨hz, hzL, hzU⟩
  · omega
  · exact hWidth
  · rcases hLower with he | hg
    · exact hF.trans (RegularCutAt.gap hMesh (he ▸ hHL) hz hxz)
    · omega
  · omega
  · omega
  · omega
  · omega
  · rcases hUpper with he | hg
    · exact hF.trans (RegularCutAt.gap hMesh hx (he ▸ hHU) hxz)
    · omega
  · exact hF.trans (RegularCutAt.gap hMesh hx hz hxz)

theorem nativeCapLevels_lateral_gap {start : ℤ} {height mesh fat : ℕ}
    {T E B : HalfOpenLatticeBox 2} {q : Site 2} {y : ℤ}
    (hMesh : 0 < mesh) (hFM : fat ≤ mesh)
    (hT : HasRegularEndpoints B mesh T)
    (hQ : ∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ)))
    (hY : RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ)))
    (hOrdered : ∀ j, T.lower j ≤ T.upper j)
    (hNest : (hull mesh T q y).IsNestedIn E)
    (hLower : ∀ j, E.lower j = (hull mesh T q y).lower j ∨ (fat : ℤ) ≤ (hull mesh T q y).lower j - E.lower j)
    (hUpper : ∀ j, E.upper j = (hull mesh T q y).upper j ∨ (fat : ℤ) ≤ E.upper j - (hull mesh T q y).upper j)
    (hWidth : ∀ j, (fat : ℤ) ≤ E.upper j - E.lower j)
    (j : Fin 2) (x z : ℤ)
    (hx : x ∈ bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y) j.succ)
    (hz : z ∈ bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y) j.succ)
    (hxz : x < z) : (fat : ℤ) ≤ z - x := by
  classical
  obtain ⟨l, hl, r, hr, hL, hU⟩ := nativeHull_regularEndpoints hT hQ hY j
  have hTag (u : ℤ) (hu : u ∈ bentTrackChartLevels (tailPrismBox start height E)
      (nativeCapObstacle start height mesh T q y) j.succ) :
      u = E.lower j ∨ u = E.upper j ∨
        (RegularCutAt B mesh j u ∧ (hull mesh T q y).lower j ≤ u ∧ u ≤ (hull mesh T q y).upper j) := by
    simp only [bentTrackChartLevels, nativeCapObstacle, tailPrismBox, Fin.cons_succ,
      Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | ⟨k, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨lo, hlo, _, _, hLo, _⟩ := TerminalEscapePartition.primitive_regularEndpoints hT hQ hY k j
      exact Or.inr (Or.inr ⟨⟨lo, hlo, hLo⟩,
        (TerminalEscapePartition.primitive_endpoints_above_hull mesh T q y hOrdered k j).1,
        (TerminalEscapePartition.primitive_endpoints_below_hull mesh T q y hOrdered k j).1⟩)
    · obtain ⟨_, _, hi, hhi, _, hHi⟩ := TerminalEscapePartition.primitive_regularEndpoints hT hQ hY k j
      exact Or.inr (Or.inr ⟨⟨hi, hhi, hHi⟩,
        (TerminalEscapePartition.primitive_endpoints_above_hull mesh T q y hOrdered k j).2,
        (TerminalEscapePartition.primitive_endpoints_below_hull mesh T q y hOrdered k j).2⟩)
  exact regularLocalCuts_outer_gap hMesh hFM (E.lower j) (E.upper j)
    ((hull mesh T q y).lower j) ((hull mesh T q y).upper j) x z ⟨l, hl, hL⟩ ⟨r, hr, hU⟩
    (hNest j) (hLower j) (hUpper j) (hWidth j) (hTag x hx) (hTag z hz) hxz

end ContinuousRectangleTilings

end

/-! Actual cap-corner selection and the exact unchanged-native partition. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes



theorem nativeCapAnnulus_union_escape (start : ℤ) (height mesh : ℕ)
    (T E : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hSub : cells mesh T q y ⊆ E.finsetCells) :
    nativeCapAnnulus start height mesh T E q y ∪
      tailPrismCells start height (cells mesh T q y) = (tailPrismBox start height E).finsetCells := by
  classical
  ext u
  simp only [nativeCapAnnulus, exterior, Finset.mem_union, mem_tailPrismCells,
    Finset.mem_sdiff, ← tailPrismCells_box]
  have hs := hSub (a := fun j => u j.succ)
  tauto

theorem nativeCapAnnulus_disjoint_escape (start : ℤ) (height mesh : ℕ)
    (T E : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    Disjoint (nativeCapAnnulus start height mesh T E q y)
      (tailPrismCells start height (cells mesh T q y)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hu' := (mem_tailPrismCells _ _ _ u).mp hu
  have hv' := (mem_tailPrismCells _ _ _ u).mp hv
  exact (Finset.mem_sdiff.mp hu'.2.2).2 hv'.2.2



end ContinuousRectangleTilings

end

/-! Fill the old native escape and its new annulus as one literal prism.
The source room is retained as one cell, and every annular cell is retained.
In particular the outer endpoint phase need not equal the old native phase. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem exists_enlargedNativePrismChart_of_annulus
    (start : ℤ) (height mesh fat : ℕ) (T E : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hFat : 0 < fat) (hFH : fat ≤ height)
    (hTFat : ∀ j, (fat : ℤ) ≤ T.upper j - T.lower j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (mesh : ℤ) ≤ T.lower 0)
    (hHull : (hull mesh T q y).IsNestedIn E)
    (hLive : ∀ k ∈ TerminalEscapePartition.live mesh T q y, ∀ j,
      (fat : ℤ) ≤ (TerminalEscapePartition.primitive mesh T q y k).upper j -
        (TerminalEscapePartition.primitive mesh T q y k).lower j)
    (C : ExteriorFatChart fat (nativeCapAnnulus start height mesh T E q y))
    (hGrid : ∀ v, (C.cell v).IsGridCell
      (bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y)))
    (hGap : ∀ j l u,
      l ∈ bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y) j →
      u ∈ bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y) j →
      l < u → (fat : ℤ) ≤ u - l) :
    ∃ A : ExteriorFatChart fat (tailPrismBox start height E).finsetCells,
      A.count ≤ 7 + C.count ∧
      ∃ source : Fin A.count, A.cell source = tailPrismBox start height T ∧
      ∃ e : Fin C.count ↪ Fin A.count,
        (∀ v, A.cell (e v) = C.cell v) ∧ (∀ v, source ≠ e v) := by
  classical
  let L := TerminalEscapePartition.live mesh T q y
  let oldBox (i : ↥L) := nativeCapObstacle start height mesh T q y i.val
  let box : ↥L ⊕ Fin C.count → HalfOpenLatticeBox 3 := Sum.elim oldBox C.cell
  have hF : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
  have hOrdered (j : Fin 2) : T.lower j ≤ T.upper j := by have := hTFat j; omega
  have hSource : (.inl 0 : TerminalEscapePartition.Index) ∈ L := by
    apply (TerminalEscapePartition.mem_live _ _ _ _ _).mpr
    intro j
    rw [TerminalEscapePartition.primitive_source]
    have := hTFat j
    omega
  let source : ↥L := ⟨.inl 0, hSource⟩
  have hOldCover : Finset.univ.biUnion (fun i : ↥L => (oldBox i).finsetCells) =
      tailPrismCells start height (cells mesh T q y) := by
    rw [← TerminalEscapePartition.live_cover mesh T q y hOrdered hX]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, oldBox, nativeCapObstacle,
      ← tailPrismCells_box, mem_tailPrismCells]
    constructor
    · rintro ⟨i, hl, hu, hp⟩
      exact ⟨hl, hu, i.val, i.property, hp⟩
    · rintro ⟨hl, hu, i, hi, hp⟩
      exact ⟨⟨i, hi⟩, hl, hu, hp⟩
  have hOldSub (i : ↥L) : (oldBox i).finsetCells ⊆
      tailPrismCells start height (cells mesh T q y) := by
    rw [← hOldCover]
    exact Finset.subset_biUnion_of_mem (fun i : ↥L => (oldBox i).finsetCells) (Finset.mem_univ i)
  have hEscape : cells mesh T q y ⊆ E.finsetCells :=
    (hull_contains mesh T q y).trans hHull.finsetCells_subset
  have hCover : Finset.univ.biUnion (fun i => (box i).finsetCells) =
      (tailPrismBox start height E).finsetCells := by
    rw [← nativeCapAnnulus_union_escape start height mesh T E q y hEscape,
      ← hOldCover]
    conv_rhs => lhs; rw [← C.cover]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      cases i with
      | inl i => exact Or.inr ⟨i, hi⟩
      | inr i => exact Or.inl ⟨i, hi⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨.inr i, hi⟩
      · exact ⟨.inl i, hi⟩
  have hOldPair : Pairwise fun i j : ↥L => Disjoint (oldBox i).finsetCells (oldBox j).finsetCells := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    have hp := TerminalEscapePartition.primitive_disjoint mesh T q y (hOrdered 1) hX hne
    change z ∈ (tailPrismBox start height (TerminalEscapePartition.primitive mesh T q y i.val)).finsetCells at hzi
    change z ∈ (tailPrismBox start height (TerminalEscapePartition.primitive mesh T q y j.val)).finsetCells at hzj
    rw [← tailPrismCells_box] at hzi hzj
    exact Finset.disjoint_left.mp hp ((mem_tailPrismCells _ _ _ z).mp hzi).2.2
      ((mem_tailPrismCells _ _ _ z).mp hzj).2.2
  have hCross (i : ↥L) (v : Fin C.count) : Disjoint (oldBox i).finsetCells (C.cell v).finsetCells :=
    (nativeCapAnnulus_disjoint_escape start height mesh T E q y).symm.mono (hOldSub i) (C.cell_subset v)
  have hPair : Pairwise fun i j => Disjoint (box i).finsetCells (box j).finsetCells := by
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hOldPair (fun he => hij (congrArg Sum.inl he))
      | inr j => exact hCross i j
    | inr i =>
      cases j with
      | inl j => exact (hCross j i).symm
      | inr j =>
        apply Finset.disjoint_left.mpr
        intro u hu hv
        exact Set.disjoint_left.mp (C.disjoint (fun he => hij (congrArg Sum.inr he)))
          (((C.cell i).mem_finsetCells_iff _).mp hu) (((C.cell j).mem_finsetCells_iff _).mp hv)
  have hWidth (i : ↥L ⊕ Fin C.count) (j : Fin 3) : (fat : ℤ) ≤ (box i).upper j - (box i).lower j := by
    cases i with
    | inl i =>
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [box, oldBox, Sum.elim_inl, nativeCapObstacle, tailPrismBox, Fin.cons_zero,
          add_sub_cancel_left] using Int.ofNat_le.mpr hFH
      · exact hLive i.val i.property j
    | inr i => exact C.width i j
  let levels := bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y)
  have hCuts (i : ↥L ⊕ Fin C.count) (j : Fin 3) :
      (box i).lower j ∈ levels j ∧ (box i).upper j ∈ levels j := by
    cases i with
    | inl i =>
      have hl : (oldBox i).lower j ∈ Finset.univ.biUnion
          (fun k => {(nativeCapObstacle start height mesh T q y k).lower j,
            (nativeCapObstacle start height mesh T q y k).upper j}) :=
        Finset.mem_biUnion.mpr ⟨i.val, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
      have hu : (oldBox i).upper j ∈ Finset.univ.biUnion
          (fun k => {(nativeCapObstacle start height mesh T q y k).lower j,
            (nativeCapObstacle start height mesh T q y k).upper j}) :=
        Finset.mem_biUnion.mpr ⟨i.val, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)⟩
    | inr i => exact ⟨(hGrid i j).1, (hGrid i j).2.1⟩
  have hConn : RegionPathConnected WireGridAdjacent
      ((tailPrismBox start height E).finsetCells : Set (Site 3)) := by
    intro u v hu hv
    have hp := (tailPrismBox start height E).unit_connected
      (((tailPrismBox start height E).mem_finsetCells_iff _).mp hu)
      (((tailPrismBox start height E).mem_finsetCells_iff _).mp hv)
    apply Relation.ReflTransGen.mono ?_ hp
    rintro x z ⟨hx, hz, j, hStep, hOther⟩
    exact ⟨((tailPrismBox start height E).mem_finsetCells_iff _).mpr hx,
      ((tailPrismBox start height E).mem_finsetCells_iff _).mpr hz,
      j, hStep.imp Eq.symm Eq.symm, hOther⟩
  obtain ⟨A, hCount, e, hCell⟩ := exists_partitionFatChart (.inl source) fat hFat _ box
    hCover hPair hWidth levels hCuts hGap hConn
  have hCard : Fintype.card ↥L ≤ 7 := by
    simpa only [Fintype.card_coe] using TerminalEscapePartition.live_card_le mesh T q y
  refine ⟨A, ?_, e (.inl source), ?_, ⟨fun v => e (.inr v), ?_⟩, ?_, ?_⟩
  · rw [hCount, Fintype.card_sum, Fintype.card_fin]
    omega
  · simpa only [box, Sum.elim_inl, oldBox, source, nativeCapObstacle,
      TerminalEscapePartition.primitive_source] using hCell (.inl source)
  · intro v w he
    exact Sum.inr_injective (e.injective he)
  · intro v
    exact hCell (.inr v)
  · intro v he
    exact Sum.inl_ne_inr (e.injective he)

theorem exists_enlargedNativePrismChart (start : ℤ) (height mesh fat normalRoom sideRoom : ℕ)
    (T E B : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ) (reflected : Bool) (corner : Fin 2 → Bool)
    (hMesh : 0 < mesh) (hFat : 0 < fat) (hSide : 0 < sideRoom)
    (hFM : fat ≤ mesh) (hFH : fat ≤ height) (hNH : normalRoom ≤ height)
    (hT : T.IsNestedIn E) (hTFat : ∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (mesh : ℤ) ≤ T.lower 0)
    (hQInside : ∀ j, E.lower j < q j ∧ q j + (mesh : ℤ) < E.upper j)
    (hyInside : E.lower 1 ≤ y ∧ y + (mesh : ℤ) ≤ E.upper 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < E.upper j - E.lower j)
    (hLowerGap : ∀ j, E.lower j = (hull mesh T q y).lower j ∨ (fat : ℤ) ≤ (hull mesh T q y).lower j - E.lower j)
    (hUpperGap : ∀ j, E.upper j = (hull mesh T q y).upper j ∨ (fat : ℤ) ≤ E.upper j - (hull mesh T q y).upper j)
    (hTGrid : HasRegularEndpoints B mesh T)
    (hQGrid : ∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ)))
    (hYGrid : RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ)))
    (hEWidth : ∀ j, (sideRoom : ℤ) ≤ E.upper j - E.lower j)
    (hCorner : ∀ j, if corner j then E.lower j + (sideRoom : ℤ) ≤ (hull mesh T q y).lower j
      else (hull mesh T q y).upper j + (sideRoom : ℤ) ≤ E.upper j)
    (hLive : ∀ k ∈ TerminalEscapePartition.live mesh T q y, ∀ j,
      (fat : ℤ) ≤ (TerminalEscapePartition.primitive mesh T q y k).upper j -
        (TerminalEscapePartition.primitive mesh T q y k).lower j) :
    ∃ A : ExteriorFatChart fat (tailPrismBox start height E).finsetCells,
      A.count ≤ 7 + ((2 + 2 * 7) * (2 + 2 * 7)) ^ 3 ∧
      ∃ source target : Fin A.count, source ≠ target ∧
        A.cell source = tailPrismBox start height T ∧
        (A.cell target).IsNestedIn (tailPrismBox start height E) ∧
        (if reflected then (A.cell target).lower 0 = start else (A.cell target).upper 0 = start + height) ∧
        (normalRoom : ℤ) ≤ (A.cell target).upper 0 - (A.cell target).lower 0 ∧
        (∀ j : Fin 2, (if corner j then (A.cell target).lower j.succ = E.lower j
          else (A.cell target).upper j.succ = E.upper j) ∧
          (sideRoom : ℤ) ≤ (A.cell target).upper j.succ - (A.cell target).lower j.succ) := by
  classical
  obtain ⟨C, hCount, hGrid, v, hNest, hFace, hNormal, hLateral⟩ :=
    exists_nativeAnnulusChart_arbitrary_enclosure start height mesh fat normalRoom sideRoom T E B q y D R reflected corner
      hMesh hFat hSide hFM hFH hNH hT hTFat hX hQInside hyInside hD hR hQ hy hRoom
      hLowerGap hUpperGap hTGrid hQGrid hYGrid hEWidth hCorner
  have hOrdered (j : Fin 2) := (hT j).2.1
  have hHull := hull_nested mesh T E q y hMesh hT
    (fun j => ⟨(hQInside j).1.le, (hQInside j).2.le⟩) hyInside
  have hTF (j : Fin 2) : (fat : ℤ) ≤ T.upper j - T.lower j :=
    (Int.ofNat_le.mpr hFM).trans (hTFat j)
  have hEF (j : Fin 2) : (fat : ℤ) ≤ E.upper j - E.lower j := by
    have hn := hT j
    have hw := hTF j
    omega
  have hGap : ∀ j l u,
      l ∈ bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y) j →
      u ∈ bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y) j →
      l < u → (fat : ℤ) ≤ u - l := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · intro l u hl hu hlu
      have hl' := (nativeCapLevels_normal start height mesh T E q y l).mp hl
      have hu' := (nativeCapLevels_normal start height mesh T E q y u).mp hu
      have hh : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hFH
      rcases hl' with rfl | rfl <;> rcases hu' with rfl | rfl <;> omega
    · exact nativeCapLevels_lateral_gap hMesh hFM hTGrid hQGrid hYGrid hOrdered hHull
        hLowerGap hUpperGap hEF k
  obtain ⟨A, hA, source, hSource, e, hCell, hNe⟩ :=
    exists_enlargedNativePrismChart_of_annulus start height mesh fat T E q y hFat hFH hTF hX
      hHull hLive C hGrid hGap
  refine ⟨A, hA.trans (Nat.add_le_add_left hCount 7), source, e v, hNe v, hSource, ?_⟩
  simpa only [hCell] using And.intro hNest (And.intro hFace (And.intro hNormal hLateral))

end ContinuousRectangleTilings

end

/-! Emit through a fixed-size window strictly inside the lateral walls.
The marked corner cell stays literal; only its selected subwindow is inset. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours







theorem nativeCapInsetCornerWindow_width (start : ℤ) (capHeight normalDepth side pad : ℕ)
    (reflected : Bool) (corner : Fin 2 → Bool) (E : HalfOpenLatticeBox 2) :
    (nativeCapInsetCornerWindow start capHeight normalDepth side pad reflected corner E).upper 0 -
      (nativeCapInsetCornerWindow start capHeight normalDepth side pad reflected corner E).lower 0 = normalDepth ∧
    ∀ j : Fin 2, (nativeCapInsetCornerWindow start capHeight normalDepth side pad reflected corner E).lower j.succ =
        nativeCapInsetCornerAnchor E side pad corner j ∧
      (nativeCapInsetCornerWindow start capHeight normalDepth side pad reflected corner E).upper j.succ =
        nativeCapInsetCornerAnchor E side pad corner j + side := by
  constructor
  · simp [nativeCapInsetCornerWindow, tailPrismBox]
  · exact fun _ => ⟨rfl, rfl⟩

theorem nativeCapInsetCornerWindow_nested (start : ℤ) (capHeight normalDepth side pad : ℕ)
    (reflected : Bool) (corner : Fin 2 → Bool) (E : HalfOpenLatticeBox 2) (C : HalfOpenLatticeBox 3)
    (hFace : if reflected then C.lower 0 = start else C.upper 0 = start + capHeight)
    (hNormal : (normalDepth : ℤ) ≤ C.upper 0 - C.lower 0)
    (hLateral : ∀ j : Fin 2, (if corner j then C.lower j.succ = E.lower j else C.upper j.succ = E.upper j) ∧
      ((side + 2 * pad : ℕ) : ℤ) ≤ C.upper j.succ - C.lower j.succ) :
    (nativeCapInsetCornerWindow start capHeight normalDepth side pad reflected corner E).IsNestedIn C := by
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · cases reflected <;>
      simp only [Bool.false_eq_true, if_false, if_true] at hFace <;>
      simp only [nativeCapInsetCornerWindow, tailPrismBox, Bool.false_eq_true, if_false, if_true, Fin.cons_zero] <;>
      have hn : (0 : ℤ) ≤ normalDepth := Int.natCast_nonneg _ <;> omega
  · have hk := hLateral k
    change C.lower k.succ ≤ nativeCapInsetCornerAnchor E side pad corner k ∧
      nativeCapInsetCornerAnchor E side pad corner k ≤ nativeCapInsetCornerAnchor E side pad corner k + side ∧
      nativeCapInsetCornerAnchor E side pad corner k + side ≤ C.upper k.succ
    have hs : (0 : ℤ) ≤ side := Int.natCast_nonneg _
    have hp : (0 : ℤ) ≤ pad := Int.natCast_nonneg _
    cases hc : corner k <;>
      simp only [nativeCapInsetCornerAnchor, hc, Bool.false_eq_true, if_false, if_true] at hk ⊢ <;>
      push_cast at hk <;> omega





end ContinuousRectangleTilings

end

/-! A single actual positive outlet for the full enlarged native prism.
The old physical hole remains in its original, undivided source cell. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem TwoAxisCondition.exists_insetNativePrismOutlet_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D₀ : ℕ, 0 < D₀ ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D₀ ≤ (M : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap outputHeight pad : ℕ, clear ≤ gap → a * M + gap ≤ outputHeight →
      let depth := a * M + gap
      let side := 2 * depth + 2 * gap + K * (a * M + M + gap)
      let outerSide := side + 2 * pad
      ∀ (start : ℤ) (height mesh : ℕ)
        (T E B : HalfOpenLatticeBox 2) (ambient old : HalfOpenLatticeBox 3)
        (q : Site 2) (y D R : ℤ) (reflected : Bool) (corner : Fin 2 → Bool),
      0 < mesh → fat ≤ mesh → fat ≤ height → depth ≤ height →
      T.IsNestedIn E → (∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j) →
      (T.upper 0 ≤ q 0 ∨ q 0 + (mesh : ℤ) ≤ T.lower 0) →
      (∀ j, E.lower j < q j ∧ q j + (mesh : ℤ) < E.upper j) →
      (E.lower 1 ≤ y ∧ y + (mesh : ℤ) ≤ E.upper 1) →
      0 ≤ D → 0 ≤ R → (∀ j, |q j - T.lower j| ≤ D) → |y - T.lower 1| ≤ R →
      (∀ j, T.upper j - T.lower j + 2 * (D + R) < E.upper j - E.lower j) →
      (∀ j, E.lower j = (hull mesh T q y).lower j ∨ (fat : ℤ) ≤ (hull mesh T q y).lower j - E.lower j) →
      (∀ j, E.upper j = (hull mesh T q y).upper j ∨ (fat : ℤ) ≤ E.upper j - (hull mesh T q y).upper j) →
      HasRegularEndpoints B mesh T →
      (∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ))) →
      (RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ))) →
      (∀ j, (outerSide : ℤ) ≤ E.upper j - E.lower j) →
      (∀ j, if corner j then E.lower j + (outerSide : ℤ) ≤ (hull mesh T q y).lower j
        else (hull mesh T q y).upper j + (outerSide : ℤ) ≤ E.upper j) →
      (∀ k ∈ TerminalEscapePartition.live mesh T q y, ∀ j,
        (fat : ℤ) ≤ (TerminalEscapePartition.primitive mesh T q y k).upper j -
          (TerminalEscapePartition.primitive mesh T q y k).lower j) →
      (tailPrismBox start height E).IsNestedIn ambient →
      old.IsNestedIn (tailPrismBox start height T) →
      (∀ j, (minimum : ℤ) ≤ old.upper j - old.lower j ∧ old.upper j - old.lower j ≤ (oldBound : ℤ)) →
      (∀ j, (old.lower j = (tailPrismBox start height T).lower j ∧
          (tailPrismBox start height T).lower j = ambient.lower j) ∨
        (clear : ℤ) ≤ old.lower j - (tailPrismBox start height T).lower j) →
      (∀ j, (old.upper j = (tailPrismBox start height T).upper j ∧
          (tailPrismBox start height T).upper j = ambient.upper j) ∨
        (clear : ℤ) ≤ (tailPrismBox start height T).upper j - old.upper j) →
      ∃ X : ExteriorReceiver P M a K gap (tailPrismBox start height E),
        X.source = nativeCapInsetCornerWindow start height depth side pad reflected corner E ∧
        X.axis = 0 ∧ X.reflected = reflected ∧ X.height = outputHeight ∧
        (∀ j : Fin 2, nativeCapInsetCornerAnchor E side pad corner j ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ nativeCapInsetCornerAnchor E side pad corner j + (side : ℤ)) ∧
        FiniteRegionTiling P (((tailPrismBox start height E).finsetCells \ old.finsetCells) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P
          ((tailPrismBox start height E).finsetCells \ old.finsetCells) := by
  classical
  obtain ⟨D₀, hD₀, fill⟩ := hP.exists_positivePhysicalWindowOutlet_three
  refine ⟨D₀, hD₀, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMinimum, fun a hA haM oldBound => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ :=
    fill a hA haM (7 + ((2 + 2 * 7) * (2 + 2 * 7)) ^ 3) oldBound
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap outputHeight pad hGap hOutput depth side outerSide start height mesh T E B ambient old q y D R reflected corner
    hMesh hFM hFH hDH hT hTFat hX hQInside hyInside hD hR hQ hy hRoom
    hLowerGap hUpperGap hTGrid hQGrid hYGrid hEWidth hCorner hLive hAmbient hOld hOldWidth hLower hUpper
  have ha : 0 < a := hMinimum.trans_le hA
  have hDepth : 0 < depth := (Nat.mul_pos ha M.pos).trans_le (Nat.le_add_right _ _)
  have hSide : 0 < side := by dsimp [side]; omega
  have hOuterSide : 0 < outerSide := by dsimp [outerSide]; omega
  obtain ⟨A, hCount, src, dst, hNe, hSrc, hNest, hFace, hNormal, hLateral⟩ :=
    exists_enlargedNativePrismChart start height mesh fat depth outerSide T E B q y D R reflected corner
      hMesh hFat hOuterSide hFM hFH hDH hT hTFat hX hQInside hyInside hD hR hQ hy hRoom
      hLowerGap hUpperGap hTGrid hQGrid hYGrid hEWidth hCorner hLive
  let S := nativeCapInsetCornerWindow start height depth side pad reflected corner E
  have hSource : S.IsNestedIn (A.cell dst) :=
    nativeCapInsetCornerWindow_nested start height depth side pad reflected corner E (A.cell dst) hFace hNormal hLateral
  have hOldNest : old.IsNestedIn (A.cell src) := hSrc.symm ▸ hOld
  have hOldClear : A.HoleClear clear src old := by
    apply A.holeClear_of_ambient_margins (Int.natCast_pos.mpr hFat) ambient
      hAmbient.finsetCells_subset clear src old
    · simpa only [hSrc] using hLower
    · simpa only [hSrc] using hUpper
  have hSourceFace : if reflected then S.lower 0 = (tailPrismBox start height E).lower 0
      else S.upper 0 = (tailPrismBox start height E).upper 0 := by
    cases reflected <;> simp [S, nativeCapInsetCornerWindow, tailPrismBox]
  have hSourceDepth : ((a * M + gap : ℕ) : ℤ) ≤ S.upper 0 - S.lower 0 := by
    change (depth : ℤ) ≤ _
    rw [(nativeCapInsetCornerWindow_width start height depth side pad reflected corner E).1]
  have hSourceWidth (j : Fin 3) (hj : j ≠ 0) :
      2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ S.upper j - S.lower j := by
    refine Fin.cases (fun h => False.elim (h rfl)) (fun k _ => ?_) j hj
    change _ ≤ nativeCapInsetCornerAnchor E side pad corner k + (side : ℤ) - nativeCapInsetCornerAnchor E side pad corner k
    have hs : (side : ℤ) = 2 * (depth : ℤ) + 2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) := by
      dsimp [side]
    dsimp only [depth] at hs
    omega
  obtain ⟨X, hSourceX, hAxis, hRef, hHeight, hFrame, hPositive, hCharge⟩ :=
    fill gap outputHeight hGap hOutput (tailPrismBox start height E) A src dst old S 0 reflected
      hNe hCount (Finset.Subset.refl _) hOldNest hOldWidth hOldClear hNest hSource hSourceFace
      hSourceDepth hSourceWidth
  refine ⟨X, hSourceX, hAxis, hRef, hHeight, ?_, hPositive, hCharge⟩
  intro j
  exact hFrame j.succ (Fin.succ_ne_zero j)

end ContinuousRectangleTilings

end

/-! Whole old physical boxes remain in their native nodes, which avoid every full foreign carrier. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

variable {κ ι : Type} [Fintype κ]
  {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
  {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
  {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
    (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
    N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)

include G

theorem RawWholeFingerGeometry.nativeSourceBox_eq_room (i : κ) :
    tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i) = room i := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · rfl
  · change nativeRoomStart room i + (nativeRoomHeight room i : ℤ) = (room i).upper 0
    rw [G.source_height_cast]
    dsimp only [nativeRoomStart]
    omega
  · rfl



include S



end ContinuousRectangleTilings

end

/-! Produce actual native packets in the inset lateral base of the later
collector, while keeping the full first native box and original hole. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

theorem TwoAxisCondition.exists_selectedInsetNativeOutlets_three_p2mProof_d1a180fe85ea
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D₀ : ℕ, 0 < D₀ ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D₀ ≤ (M : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap outputHeight receiverPad : ℕ, clear ≤ gap → a * M + gap ≤ outputHeight →
      let depth := a * M + gap
      let side := 2 * depth + 2 * gap + K * (a * M + M + gap)
      let outerSide := side + 2 * receiverPad
      ∀ (mesh : ℕ+), fat ≤ (mesh : ℕ) → clear ≤ (mesh : ℕ) → depth ≤ (mesh : ℕ) →
      ∀ {κ ι : Type} [Fintype κ] {ambient : HalfOpenLatticeBox 3}
        {physical room : κ → HalfOpenLatticeBox 3} {capDepth normalPeriod : ℕ} {lo hi phase : ℤ}
        (_G : RawWholeFingerGeometry mesh oldBound capDepth ambient physical room lo hi phase normalPeriod)
        {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
        {N rodCount escapeGap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (_S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
          (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
          N rodCount mesh (wholeFingerWidth oldBound mesh capDepth) mesh escapeGap margin length q y level spineY),
      (mesh : ℕ) ≤ escapeGap → (mesh : ℕ) ≤ margin →
      (∀ i, y i + 2 * (mesh : ℤ) ≤ ambient.upper 2) →
      (∀ i j, (minimum : ℤ) ≤ (physical i).upper j - (physical i).lower j ∧
        (physical i).upper j - (physical i).lower j ≤ (oldBound : ℤ)) →
      ∀ (E : κ → HalfOpenLatticeBox 2) (corner : κ → Fin 2 → Bool),
      (∀ i, (hull mesh (nativeRoomBase room i) (q i) (y i)).IsNestedIn (E i) ∧
        (E i).IsNestedIn (RodPrivateColumns.transverse ambient)) →
      (∀ i j, (E i).lower j < q i j ∧ q i j + (mesh : ℤ) < (E i).upper j) →
      (∀ i, (E i).lower 1 ≤ y i ∧ y i + (mesh : ℤ) ≤ (E i).upper 1) →
      (∀ i j, (nativeRoomBase room i).upper j - (nativeRoomBase room i).lower j +
        2 * ((PrivateColumnPlacement.lookupWidth N (N + rodCount) mesh
          (wholeFingerWidth oldBound mesh capDepth) mesh escapeGap : ℤ) + margin +
          SparseDetours.reach N mesh mesh mesh escapeGap) < (E i).upper j - (E i).lower j) →
      (∀ i j, (E i).lower j = (hull mesh (nativeRoomBase room i) (q i) (y i)).lower j ∨
        (fat : ℤ) ≤ (hull mesh (nativeRoomBase room i) (q i) (y i)).lower j - (E i).lower j) →
      (∀ i j, (E i).upper j = (hull mesh (nativeRoomBase room i) (q i) (y i)).upper j ∨
        (fat : ℤ) ≤ (E i).upper j - (hull mesh (nativeRoomBase room i) (q i) (y i)).upper j) →
      (∀ i j, (outerSide : ℤ) ≤ (E i).upper j - (E i).lower j) →
      (∀ i j, if corner i j then (E i).lower j + (outerSide : ℤ) ≤ (hull mesh (nativeRoomBase room i) (q i) (y i)).lower j
        else (hull mesh (nativeRoomBase room i) (q i) (y i)).upper j + (outerSide : ℤ) ≤ (E i).upper j) →
      ∀ (i : κ) (reflected : Bool),
      ∃ X : ExteriorReceiver P M a K gap (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (E i)),
        X.source = nativeCapInsetCornerWindow (nativeRoomStart room i) (nativeRoomHeight room i) depth side receiverPad reflected (corner i) (E i) ∧
        X.axis = 0 ∧ X.reflected = reflected ∧ X.height = outputHeight ∧
        (∀ j : Fin 2, nativeCapInsetCornerAnchor (E i) side receiverPad (corner i) j ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ nativeCapInsetCornerAnchor (E i) side receiverPad (corner i) j + (side : ℤ)) ∧
        FiniteRegionTiling P (((tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (E i)).finsetCells \
          (physical i).finsetCells) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P
          ((tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (E i)).finsetCells \ (physical i).finsetCells) := by
  classical
  obtain ⟨D₀, hD₀, init⟩ := hP.exists_insetNativePrismOutlet_three
  refine ⟨D₀, hD₀, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, init⟩ := init M hM hDM
  refine ⟨minimum, hMinimum, fun a hA haM oldBound => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := init a hA haM oldBound
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap outputHeight receiverPad hGap hOutput depth side outerSide mesh hFatMesh hClearMesh hDepthMesh κ ι _
    ambient physical room capDepth normalPeriod lo hi phase G J R normal own N rodCount escapeGap margin length
    q y level spineY S hEscapeGap hMargin hYUpper hOld E corner hE hQInside hYInside hRoom hLower hUpper hWidth hCorner i reflected
  let B := RodPrivateColumns.transverse ambient
  let T := nativeRoomBase room i
  let D : ℤ := (PrivateColumnPlacement.lookupWidth N (N + rodCount) mesh
    (wholeFingerWidth oldBound mesh capDepth) mesh escapeGap : ℤ) + margin
  let r : ℤ := SparseDetours.reach N mesh mesh mesh escapeGap
  have hHeight : (mesh : ℕ) ≤ nativeRoomHeight room i := by
    apply Int.ofNat_le.mp
    rw [G.source_height_cast]
    exact G.fat i 0
  have hT : T.IsNestedIn (E i) := by
    have hTH : T.IsNestedIn (hull mesh T (q i) (y i)) := by
      intro j
      have ht : T.lower j ≤ T.upper j := (S.sourceInside i j).2.1
      fin_cases j
      · exact ⟨min_le_left _ _, ht, le_max_left _ _⟩
      · exact ⟨(min_le_left _ _).trans (min_le_left _ _), ht,
          (le_max_left _ _).trans (le_max_left _ _)⟩
    exact fun j => ⟨((hE i).1 j).1.trans (hTH j).1, (hTH j).2.1,
      (hTH j).2.2.trans ((hE i).1 j).2.2⟩
  have hQNear (j : Fin 2) : |q i j - T.lower j| ≤ D :=
    (S.native.columns i (Finset.mem_univ _) j).2.2.1
  have hY : |y i - T.lower 1| ≤ r := S.native.escape.near i (Finset.mem_univ _)
  have hAmbient : (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (E i)).IsNestedIn ambient := by
    intro j
    refine Fin.cases ?_ (fun k => (hE i).2 k) j
    change ambient.lower 0 ≤ nativeRoomStart room i ∧ nativeRoomStart room i ≤
      nativeRoomStart room i + (nativeRoomHeight room i : ℤ) ∧
      nativeRoomStart room i + (nativeRoomHeight room i : ℤ) ≤ ambient.upper 0
    rw [G.source_height_cast]
    have hn := G.inside i 0
    dsimp [nativeRoomStart]
    omega
  apply fill gap outputHeight receiverPad hGap hOutput (nativeRoomStart room i) (nativeRoomHeight room i) mesh
    T (E i) B ambient (physical i) (q i) (y i) D r reflected (corner i)
    mesh.pos hFatMesh (hFatMesh.trans hHeight) (hDepthMesh.trans hHeight) hT
    (fun j => G.fat i j.succ) (S.sourceX i) (hQInside i) (hYInside i)
    (by dsimp [D]; positivity) (SparseDetours.reach_nonneg _ _ _ _ _ mesh.pos)
    hQNear hY (hRoom i) (hLower i) (hUpper i)
    (G.lateralEndpoints i) (fun j => S.q_regular_cut_labels G.lateralEndpoints hMargin i j)
    (S.y_regular_cut_labels G.lateralEndpoints hYUpper i) (hWidth i) (hCorner i)
    (fun k hk j => (Int.ofNat_le.mpr hFatMesh).trans (G.selected_native_live_fat S hEscapeGap i k hk j))
    hAmbient
  · rw [G.nativeSourceBox_eq_room]
    exact G.contains i
  · exact hOld i
  · change ∀ j, ((physical i).lower j = (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).lower j ∧
      (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).lower j = ambient.lower j) ∨
      (clear : ℤ) ≤ (physical i).lower j - (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).lower j
    simpa only [G.nativeSourceBox_eq_room] using fun j =>
      (G.lowerClear i j).imp id (fun h => (Int.ofNat_le.mpr hClearMesh).trans h)
  · change ∀ j, ((physical i).upper j = (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).upper j ∧
      (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).upper j = ambient.upper j) ∨
      (clear : ℤ) ≤ (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).upper j - (physical i).upper j
    simpa only [G.nativeSourceBox_eq_room] using fun j =>
      (G.upperClear i j).imp id (fun h => (Int.ofNat_le.mpr hClearMesh).trans h)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_selectedInsetNativeOutlets_three_p2mProof_d1a180fe85ea := @ContinuousRectangleTilings.TwoAxisCondition.exists_selectedInsetNativeOutlets_three_p2mProof_d1a180fe85ea
