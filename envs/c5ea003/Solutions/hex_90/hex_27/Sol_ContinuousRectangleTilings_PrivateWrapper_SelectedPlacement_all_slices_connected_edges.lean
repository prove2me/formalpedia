-- Prove2me | solution 1 for ContinuousRectangleTilings.PrivateWrapper.SelectedPlacement.all_slices_connected_edges
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:13:25.417543+00:00
-- url     : https://prove2.me/submissions/92436cd6-9fbb-4b14-9927-f7e9c4089770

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_fd.hex_27.Def_RectangleTilingsPrivateColumnExterior
import Definitions.hex_c5.hex_89.Def_RectangleTilingsPrivateCombPlanarExterior
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_a8.hex_f5.Def_RectangleTilingsTerminalEscapeCollars
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_8a.hex_28.Def_RectangleTilingsPrivateWrapperSliceExterior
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
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_6c.hex_b6.Def_RectangleTilingsPrismConnectivity
import Definitions.hex_a2.hex_76.Def_RectangleTilingsCombPlacement
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_0a.hex_2c.Def_RectangleTilingsLatticeShellConnectivity
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_3b.hex_b0.Def_RectangleTilingsMarkedNativeEscapes
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
import Theorems.hex_51.hex_64.Thm_ContinuousRectangleTilings_PrivateColumnComb_planar_exterior_connected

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





theorem RegionUnitAdjacent.symm {d : ℕ} (U : Finset (Site d)) : Symmetric (RegionUnitAdjacent U) := by
  intro u v h
  obtain ⟨j, hj, he⟩ := h.2.2
  refine ⟨h.2.1, h.1, j, hj.symm, fun i hi => (he i hi).symm⟩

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

theorem lower_ray_free (a : ℕ) (T : HalfOpenLatticeBox 2) (q p z : Site 2) (y : ℤ)
    (hp : p ∉ cells a T q y) (hBand : p 1 < y + a)
    (hx : z 0 = p 0) (hy : z 1 ≤ p 1) : z ∉ cells a T q y := by
  intro hz
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hz
  have hzB := ((piece a T q y k).mem_finsetCells_iff z).mp hk
  have hb := common_band a T q y k
  apply hp
  refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · simpa only [hx] using hzB 0
  · exact ⟨(hzB 1).1.trans hy, hBand.trans_le hb.2⟩

theorem upper_ray_free (a : ℕ) (T : HalfOpenLatticeBox 2) (q p z : Site 2) (y : ℤ)
    (hp : p ∉ cells a T q y) (hBand : y ≤ p 1)
    (hx : z 0 = p 0) (hy : p 1 ≤ z 1) : z ∉ cells a T q y := by
  intro hz
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hz
  have hzB := ((piece a T q y k).mem_finsetCells_iff z).mp hk
  have hb := common_band a T q y k
  apply hp
  refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · simpa only [hx] using hzB 0
  · exact ⟨hb.1.trans hBand, hy.trans_lt (hzB 1).2⟩

theorem lower_boundary_path (a : ℕ) (T B : HalfOpenLatticeBox 2) (q p : Site 2) (y : ℤ)
    (hp : p ∈ exterior a T B q y) (hBand : p 1 < y + a) :
    Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) p ![p 0, B.lower 1] := by
  obtain ⟨hpB, hpFree⟩ := Finset.mem_sdiff.mp hp
  have hpB' := (B.mem_finsetCells_iff p).mp hpB
  apply line_path
  intro z hz
  have hz' := ((lineBox p ![p 0, B.lower 1]).mem_finsetCells_iff z).mp hz
  have hx := hz' 0
  have hy := hz' 1
  change min (p 0) (p 0) ≤ z 0 ∧ z 0 < max (p 0) (p 0) + 1 at hx
  change min (p 1) (B.lower 1) ≤ z 1 ∧ z 1 < max (p 1) (B.lower 1) + 1 at hy
  rw [min_self, max_self] at hx
  rw [min_eq_right (hpB' 1).1, max_eq_left (hpB' 1).1] at hy
  have hzx : z 0 = p 0 := by omega
  have hzy : z 1 ≤ p 1 := by omega
  refine Finset.mem_sdiff.mpr ⟨?_, lower_ray_free a T q p z y hpFree hBand hzx hzy⟩
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · change B.lower 0 ≤ z 0 ∧ z 0 < B.upper 0
    rw [hzx]
    exact hpB' 0
  · change B.lower 1 ≤ z 1 ∧ z 1 < B.upper 1
    exact ⟨hy.1, hzy.trans_lt (hpB' 1).2⟩

theorem upper_boundary_path (a : ℕ) (T B : HalfOpenLatticeBox 2) (q p : Site 2) (y : ℤ)
    (hp : p ∈ exterior a T B q y) (hBand : y ≤ p 1) :
    Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) p ![p 0, B.upper 1 - 1] := by
  obtain ⟨hpB, hpFree⟩ := Finset.mem_sdiff.mp hp
  have hpB' := (B.mem_finsetCells_iff p).mp hpB
  apply line_path
  intro z hz
  have hz' := ((lineBox p ![p 0, B.upper 1 - 1]).mem_finsetCells_iff z).mp hz
  have hx := hz' 0
  have hy := hz' 1
  change min (p 0) (p 0) ≤ z 0 ∧ z 0 < max (p 0) (p 0) + 1 at hx
  change min (p 1) (B.upper 1 - 1) ≤ z 1 ∧ z 1 < max (p 1) (B.upper 1 - 1) + 1 at hy
  rw [min_self, max_self] at hx
  have hpu : p 1 ≤ B.upper 1 - 1 := by have := (hpB' 1).2; omega
  rw [min_eq_left hpu, max_eq_right hpu] at hy
  have hzx : z 0 = p 0 := by omega
  refine Finset.mem_sdiff.mpr ⟨?_, upper_ray_free a T q p z y hpFree hBand hzx hy.1⟩
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · change B.lower 0 ≤ z 0 ∧ z 0 < B.upper 0
    rw [hzx]
    exact hpB' 0
  · change B.lower 1 ≤ z 1 ∧ z 1 < B.upper 1
    exact ⟨(hpB' 1).1.trans hy.1, by omega⟩

theorem bottom_row_mem (a : ℕ) (ha : 0 < a) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y x : ℤ)
    (hT : T.IsNestedIn B) (hFat : (a : ℤ) ≤ T.upper 1 - T.lower 1)
    (hq : B.lower 1 < q 1) (hy : B.lower 1 < y) :
    ![x, B.lower 1] ∈ cells a T q y ↔
      T.lower 1 = B.lower 1 ∧ T.lower 0 ≤ x ∧ x < T.upper 0 := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    have hx := ((piece a T q y k).mem_finsetCells_iff _).mp hk 0
    have hh := ((piece a T q y k).mem_finsetCells_iff _).mp hk 1
    fin_cases k
    · change T.lower 0 ≤ x ∧ x < T.upper 0 at hx
      change min (T.lower 1) y ≤ B.lower 1 ∧ _ at hh
      have hn := (hT 1).1
      have he : T.lower 1 = B.lower 1 := by
        rcases le_total (T.lower 1) y with h | h
        · rw [min_eq_left h] at hh
          omega
        · rw [min_eq_right h] at hh
          omega
      exact ⟨he, hx⟩
    · change y ≤ B.lower 1 ∧ _ at hh
      omega
    · change min (q 1) y ≤ B.lower 1 ∧ _ at hh
      rcases le_total (q 1) y with h | h
      · rw [min_eq_left h] at hh
        omega
      · rw [min_eq_right h] at hh
        omega
  · rintro ⟨he, hx⟩
    refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ?_⟩
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · change min (T.lower 1) y ≤ B.lower 1 ∧ B.lower 1 < max (T.upper 1) (y + a)
      have hm := le_max_left (T.upper 1) (y + a)
      exact ⟨by rw [he, min_eq_left hy.le], by omega⟩

theorem top_row_mem (a : ℕ) (ha : 0 < a) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y x : ℤ)
    (hT : T.IsNestedIn B) (hFat : (a : ℤ) ≤ T.upper 1 - T.lower 1)
    (hq : q 1 + (a : ℤ) < B.upper 1) (hy : y + (a : ℤ) < B.upper 1) :
    ![x, B.upper 1 - 1] ∈ cells a T q y ↔
      T.upper 1 = B.upper 1 ∧ T.lower 0 ≤ x ∧ x < T.upper 0 := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    have hx := ((piece a T q y k).mem_finsetCells_iff _).mp hk 0
    have hh := ((piece a T q y k).mem_finsetCells_iff _).mp hk 1
    fin_cases k
    · change T.lower 0 ≤ x ∧ x < T.upper 0 at hx
      change _ ∧ B.upper 1 - 1 < max (T.upper 1) (y + a) at hh
      have hn := (hT 1).2.2
      have he : T.upper 1 = B.upper 1 := by
        rcases le_total (T.upper 1) (y + a) with h | h
        · rw [max_eq_right h] at hh
          omega
        · rw [max_eq_left h] at hh
          omega
      exact ⟨he, hx⟩
    · change _ ∧ B.upper 1 - 1 < y + a at hh
      omega
    · change _ ∧ B.upper 1 - 1 < max (q 1) y + a at hh
      rcases le_total (q 1) y with h | h
      · rw [max_eq_right h] at hh
        omega
      · rw [max_eq_left h] at hh
        omega
  · rintro ⟨he, hx⟩
    refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ?_⟩
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · change min (T.lower 1) y ≤ B.upper 1 - 1 ∧ B.upper 1 - 1 < max (T.upper 1) (y + a)
      have hm := min_le_left (T.lower 1) y
      have hM := le_max_left (T.upper 1) (y + a)
      constructor <;> omega

theorem horizontal_row_path (a : ℕ) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y row x z : ℤ)
    (hRow : B.lower 1 ≤ row ∧ row < B.upper 1)
    (hx : B.lower 0 ≤ x ∧ x < B.upper 0) (hz : B.lower 0 ≤ z ∧ z < B.upper 0)
    (hSafe : ∀ w, min x z ≤ w → w ≤ max x z → ![w, row] ∉ cells a T q y) :
    Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) ![x, row] ![z, row] := by
  apply line_path
  intro u hu
  have hu' := ((lineBox ![x, row] ![z, row]).mem_finsetCells_iff u).mp hu
  have h0 := hu' 0
  have h1 := hu' 1
  change min x z ≤ u 0 ∧ u 0 < max x z + 1 at h0
  change min row row ≤ u 1 ∧ u 1 < max row row + 1 at h1
  rw [min_self, max_self] at h1
  have he : u = ![u 0, row] := by
    funext j
    fin_cases j
    · rfl
    · change u 1 = row
      omega
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · change B.lower 0 ≤ u 0 ∧ u 0 < B.upper 0
      have hl := le_min hx.1 hz.1
      have hh := max_lt hx.2 hz.2
      omega
    · change B.lower 1 ≤ u 1 ∧ u 1 < B.upper 1
      omega
  · rw [he]
    exact hSafe (u 0) h0.1 (by omega)

private theorem horizontal_row_exit (a : ℕ) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y row x : ℤ)
    (active : Prop) (hRow : B.lower 1 ≤ row ∧ row < B.upper 1)
    (hQ : B.lower 0 < q 0 ∧ q 0 + (a : ℤ) < B.upper 0)
    (hGap : B.lower 0 < (hull a T q y).lower 0 ∨ (hull a T q y).upper 0 < B.upper 0)
    (hShape : ∀ w, ![w, row] ∈ cells a T q y ↔ active ∧ T.lower 0 ≤ w ∧ w < T.upper 0)
    (hp : ![x, row] ∈ exterior a T B q y) :
    ∃ v ∈ B.finsetCells \ (hull a T q y).finsetCells,
      Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) ![x, row] v := by
  classical
  obtain ⟨hpB, hpFree⟩ := Finset.mem_sdiff.mp hp
  have hx := ((B.mem_finsetCells_iff _).mp hpB) 0
  change B.lower 0 ≤ x ∧ x < B.upper 0 at hx
  have finish (z : ℤ) (hz : B.lower 0 ≤ z ∧ z < B.upper 0)
      (hOutside : z < (hull a T q y).lower 0 ∨ (hull a T q y).upper 0 ≤ z)
      (hSafe : ∀ w, min x z ≤ w → w ≤ max x z → ![w, row] ∉ cells a T q y) :
      ∃ v ∈ B.finsetCells \ (hull a T q y).finsetCells,
        Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) ![x, row] v := by
    refine ⟨![z, row], Finset.mem_sdiff.mpr ⟨?_, ?_⟩,
      horizontal_row_path a T B q y row x z hRow hx hz hSafe⟩
    · rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      fin_cases j
      · exact hz
      · exact hRow
    · intro hv
      have hh := (((hull a T q y).mem_finsetCells_iff _).mp hv) 0
      change (hull a T q y).lower 0 ≤ z ∧ z < (hull a T q y).upper 0 at hh
      rcases hOutside with h | h <;> omega
  by_cases hA : active
  · have hNot : ¬(T.lower 0 ≤ x ∧ x < T.upper 0) := fun h => hpFree ((hShape x).mpr ⟨hA, h⟩)
    by_cases hL : x < T.lower 0
    · apply finish (B.lower 0) ⟨le_rfl, hx.1.trans_lt hx.2⟩
        (Or.inl (by change B.lower 0 < min (T.lower 0) (q 0); exact lt_min (by omega) hQ.1))
      intro w hwL hwU hw
      have hh := (hShape w).mp hw
      rw [max_eq_left hx.1] at hwU
      omega
    · have hR : T.upper 0 ≤ x := by omega
      apply finish (B.upper 0 - 1) ⟨by omega, by omega⟩
        (Or.inr (by change max (T.upper 0) (q 0 + a) ≤ B.upper 0 - 1; exact max_le (by omega) (by omega)))
      intro w hwL hwU hw
      have hh := (hShape w).mp hw
      rw [min_eq_left (by omega : x ≤ B.upper 0 - 1)] at hwL
      omega
  · have hSafe : ∀ w, ![w, row] ∉ cells a T q y := fun w hw => hA ((hShape w).mp hw).1
    rcases hGap with h | h
    · exact finish (B.lower 0) ⟨le_rfl, hx.1.trans_lt hx.2⟩ (Or.inl h) (fun w _ _ => hSafe w)
    · exact finish (B.upper 0 - 1) ⟨by omega, by omega⟩ (Or.inr (by omega)) (fun w _ _ => hSafe w)

theorem path_end_mem {d : ℕ} (U : Finset (Site d)) {p q : Site d} (hp : p ∈ U)
    (h : Relation.ReflTransGen (RegionUnitAdjacent U) p q) : q ∈ U := by
  cases h with
  | refl => exact hp
  | tail _ hEdge => exact hEdge.2.1

theorem bottom_row_exit (a : ℕ) (ha : 0 < a) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y x : ℤ)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, B.lower j < q j ∧ q j + (a : ℤ) < B.upper j)
    (hy : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1)
    (hGap : B.lower 0 < (hull a T q y).lower 0 ∨ (hull a T q y).upper 0 < B.upper 0)
    (hp : ![x, B.lower 1] ∈ exterior a T B q y) :
    ∃ v ∈ B.finsetCells \ (hull a T q y).finsetCells,
      Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) ![x, B.lower 1] v := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  by_cases he : y = B.lower 1
  · refine ⟨![x, B.lower 1], Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1, ?_⟩, .refl⟩
    intro hh
    have hx := (((hull a T q y).mem_finsetCells_iff _).mp hh) 0
    apply (Finset.mem_sdiff.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ?_⟩
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · change y ≤ B.lower 1 ∧ B.lower 1 < y + a
      omega
  · have hY : B.lower 1 < y := by omega
    have hHeight : B.lower 1 < B.upper 1 := by have hn := hT 1; have hf := hFat 1; omega
    exact horizontal_row_exit a T B q y (B.lower 1) x (T.lower 1 = B.lower 1)
      ⟨le_rfl, hHeight⟩ (hQ 0) hGap
      (fun w => bottom_row_mem a ha T B q y w hT (hFat 1) (hQ 1).1 hY) hp

theorem top_row_exit (a : ℕ) (ha : 0 < a) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y x : ℤ)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, B.lower j < q j ∧ q j + (a : ℤ) < B.upper j)
    (hy : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1)
    (hGap : B.lower 0 < (hull a T q y).lower 0 ∨ (hull a T q y).upper 0 < B.upper 0)
    (hp : ![x, B.upper 1 - 1] ∈ exterior a T B q y) :
    ∃ v ∈ B.finsetCells \ (hull a T q y).finsetCells,
      Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) ![x, B.upper 1 - 1] v := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  by_cases he : y + (a : ℤ) = B.upper 1
  · refine ⟨![x, B.upper 1 - 1], Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1, ?_⟩, .refl⟩
    intro hh
    have hx := (((hull a T q y).mem_finsetCells_iff _).mp hh) 0
    apply (Finset.mem_sdiff.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ?_⟩
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact hx
    · change y ≤ B.upper 1 - 1 ∧ B.upper 1 - 1 < y + a
      omega
  · have hY : y + (a : ℤ) < B.upper 1 := by omega
    have hHeight : B.lower 1 < B.upper 1 := by have hn := hT 1; have hf := hFat 1; omega
    exact horizontal_row_exit a T B q y (B.upper 1 - 1) x (T.upper 1 = B.upper 1)
      ⟨by omega, by omega⟩ (hQ 0) hGap
      (fun w => top_row_mem a ha T B q y w hT (hFat 1) (hQ 1).2 hY) hp

theorem exterior_exit (a : ℕ) (ha : 0 < a) (T B : HalfOpenLatticeBox 2) (q p : Site 2) (y : ℤ)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, B.lower j < q j ∧ q j + (a : ℤ) < B.upper j)
    (hy : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1)
    (hGap : B.lower 0 < (hull a T q y).lower 0 ∨ (hull a T q y).upper 0 < B.upper 0)
    (hp : p ∈ exterior a T B q y) :
    ∃ v ∈ B.finsetCells \ (hull a T q y).finsetCells,
      Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) p v := by
  by_cases hLow : p 1 < y + a
  · have hPath := lower_boundary_path a T B q p y hp hLow
    obtain ⟨v, hv, hExit⟩ := bottom_row_exit a ha T B q y (p 0) hT hFat hQ hy hGap
      (path_end_mem _ hp hPath)
    exact ⟨v, hv, hPath.trans hExit⟩
  · have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
    have hPath := upper_boundary_path a T B q p y hp (by omega)
    obtain ⟨v, hv, hExit⟩ := top_row_exit a ha T B q y (p 0) hT hFat hQ hy hGap
      (path_end_mem _ hp hPath)
    exact ⟨v, hv, hPath.trans hExit⟩

/-- The complete exterior of one actual boundary-attached terminal escape
is lattice-connected. The source room may touch any outer faces; its
bounded hull must leave a gap in each transverse coordinate, and the
private column is strictly interior. No topological forest assertion is
assumed: paths are constructed by free rays, boundary rows and the shell. -/
theorem exterior_unit_connected (a : ℕ) (ha : 0 < a) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, B.lower j < q j ∧ q j + (a : ℤ) < B.upper j)
    (hy : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1)
    (hGap : ∀ j, B.lower j < (hull a T q y).lower j ∨ (hull a T q y).upper j < B.upper j)
    (p r : Site 2) (hp : p ∈ exterior a T B q y) (hr : r ∈ exterior a T B q y) :
    Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) p r := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hNested := hull_nested a T B q y ha hT (fun j => ⟨(hQ j).1.le, (hQ j).2.le⟩) hy
  have hInner : ∀ j, (hull a T q y).lower j < (hull a T q y).upper j := by
    have hTL : T.lower ∈ T.finsetCells := by
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      have hf := hFat j
      exact ⟨le_rfl, by omega⟩
    have hHL := hull_contains a T q y (source_mem a T y hTL |> piece_subset_cells a T q y 0)
    intro j
    have hh := (((hull a T q y).mem_finsetCells_iff _).mp hHL) j
    exact hh.1.trans_lt hh.2
  obtain ⟨v, hv, hPV⟩ := exterior_exit a ha T B q p y hT hFat hQ hy (hGap 0) hp
  obtain ⟨w, hw, hRW⟩ := exterior_exit a ha T B q r y hT hFat hQ hy (hGap 0) hr
  have hSide (j : Fin 2) : ∃ side : Bool,
      (annularGridInterval B (hull a T q y) j (some side)).1 <
        (annularGridInterval B (hull a T q y) j (some side)).2 := by
    rcases hGap j with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨s0, hs0⟩ := hSide 0
  obtain ⟨s1, hs1⟩ := hSide 1
  have hShell := shell_unit_connected B (hull a T q y) hNested hInner 0 1 (by decide) s0 s1 hs0 hs1 v w hv hw
  have hSub : B.finsetCells \ (hull a T q y).finsetCells ⊆ exterior a T B q y := by
    intro z hz
    obtain ⟨hzB, hzH⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨hzB, fun hc => hzH (hull_contains a T q y hc)⟩
  have hMid : Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) v w :=
    Relation.ReflTransGen.mono (fun _ _ h => ⟨hSub h.1, hSub h.2.1, h.2.2⟩) hShell
  exact (hPV.trans hMid).trans (Relation.ReflTransGen.symmetric (RegionUnitAdjacent.symm _) hRW)

theorem hull_local_bound (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R) :
    ∀ j, T.lower j - (D + R) ≤ (hull a T q y).lower j ∧
      (hull a T q y).upper j ≤ T.upper j + (D + R) := by
  have hq0 := abs_le.mp (hQ 0)
  have hq1 := abs_le.mp (hQ 1)
  have hy' := abs_le.mp hy
  have hf0 := hFat 0
  have hf1 := hFat 1
  intro j
  fin_cases j
  · change T.lower 0 - (D + R) ≤ min (T.lower 0) (q 0) ∧
      max (T.upper 0) (q 0 + a) ≤ T.upper 0 + (D + R)
    exact ⟨le_min (by omega) (by omega), max_le (by omega) (by omega)⟩
  · change T.lower 1 - (D + R) ≤ min (min (T.lower 1) (q 1)) y ∧
      max (max (T.upper 1) (q 1 + a)) (y + a) ≤ T.upper 1 + (D + R)
    exact ⟨le_min (le_min (by omega) (by omega)) (by omega),
      max_le (max_le (by omega) (by omega)) (by omega)⟩



end ContinuousRectangleTilings.TerminalEscapes

end

/-!
# Actual clipped collars of bounded terminal escapes

The source room may meet the ambient boundary. Expanding its bounded
escape hull by one lattice unit, and clipping at that boundary, produces
a connected exposed collar. This gives finite-family exterior paths
without requiring any clearance from columns that will be removed later.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes



theorem clippedNeighborhood_nested (B T : HalfOpenLatticeBox 2) (radius : ℤ)
    (hR : 0 ≤ radius) (hT : T.IsNestedIn B) :
    T.IsNestedIn (clippedNeighborhood B T radius) ∧
      (clippedNeighborhood B T radius).IsNestedIn B := by
  have hl (j : Fin 2) : (clippedNeighborhood B T radius).lower j ≤ T.lower j :=
    max_le (hT j).1 (by omega)
  have hu (j : Fin 2) : T.upper j ≤ (clippedNeighborhood B T radius).upper j :=
    le_min (hT j).2.2 (by omega)
  exact ⟨fun j => ⟨hl j, (hT j).2.1, hu j⟩,
    fun j => ⟨le_max_left _ _, (hl j).trans ((hT j).2.1.trans (hu j)), min_le_left _ _⟩⟩

theorem neighborhood_hull_gaps (a : ℕ) (T B : HalfOpenLatticeBox 2) (q : Site 2)
    (y D R : ℤ) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < B.upper j - B.lower j) :
    ∀ j, (clippedNeighborhood B T (D + R)).lower j < (hull a T q y).lower j ∨
      (hull a T q y).upper j < (clippedNeighborhood B T (D + R)).upper j := by
  intro j
  have hb := hull_local_bound a T q y D R hD hR hFat hQ hy j
  have hg : B.lower j < (hull a T q y).lower j ∨ (hull a T q y).upper j < B.upper j := by
    have hr := hRoom j
    omega
  rcases hg with h | h
  · exact Or.inl (max_lt h (by omega))
  · exact Or.inr (lt_min h (by omega))

theorem neighborhood_exterior_connected (a : ℕ) (ha : 0 < a)
    (T B : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQInside : ∀ j, B.lower j < q j ∧ q j + (a : ℤ) < B.upper j)
    (hyInside : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < B.upper j - B.lower j) :
    RegionPathConnected LatticeUnitAdjacent
      ((clippedNeighborhood B T (D + R)).cells \ (cells a T q y : Set (Site 2))) := by
  let E := clippedNeighborhood B T (D + R)
  have hNest := (clippedNeighborhood_nested B T (D + R) (by omega) hT).1
  have hQ' (j : Fin 2) : E.lower j < q j ∧ q j + (a : ℤ) < E.upper j := by
    have hq := abs_le.mp (hQ j)
    have hf := hFat j
    exact ⟨max_lt (hQInside j).1 (by omega), lt_min (hQInside j).2 (by omega)⟩
  have hy' : E.lower 1 ≤ y ∧ y + (a : ℤ) ≤ E.upper 1 := by
    have hh := abs_le.mp hy
    have hf := hFat 1
    exact ⟨max_le hyInside.1 (by omega), le_min hyInside.2 (by omega)⟩
  have hGaps := neighborhood_hull_gaps a T B q y D R hD hR hFat hQ hy hRoom
  intro u v hu hv
  have hp := exterior_unit_connected a ha T E q y hNest hFat hQ' hy' hGaps u v
    (Finset.mem_sdiff.mpr ⟨(E.mem_finsetCells_iff _).mpr hu.1, hu.2⟩)
    (Finset.mem_sdiff.mpr ⟨(E.mem_finsetCells_iff _).mpr hv.1, hv.2⟩)
  apply Relation.ReflTransGen.mono ?_ hp
  intro x z h
  have hx := Finset.mem_sdiff.mp h.1
  have hz := Finset.mem_sdiff.mp h.2.1
  exact ⟨⟨(E.mem_finsetCells_iff _).mp hx.1, hx.2⟩,
    ⟨(E.mem_finsetCells_iff _).mp hz.1, hz.2⟩, h.2.2⟩

theorem neighborhood_exterior_nonempty (a : ℕ) (ha : 0 < a)
    (T B : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQInside : ∀ j, B.lower j < q j ∧ q j + (a : ℤ) < B.upper j)
    (hyInside : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < B.upper j - B.lower j) :
    ((clippedNeighborhood B T (D + R)).cells \ (cells a T q y : Set (Site 2))).Nonempty := by
  let E := clippedNeighborhood B T (D + R)
  let A := hull a T q y
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hNest := hull_nested a T B q y ha hT (fun j => ⟨(hQInside j).1.le, (hQInside j).2.le⟩) hyInside
  have hBounds := hull_local_bound a T q y D R hD hR hFat hQ hy
  have hAE (j : Fin 2) : E.lower j ≤ A.lower j ∧ A.upper j ≤ E.upper j := by
    change max (B.lower j) (T.lower j - (D + R) - 1) ≤ (hull a T q y).lower j ∧
      (hull a T q y).upper j ≤ min (B.upper j) (T.upper j + (D + R) + 1)
    have hb := hBounds j
    exact ⟨max_le (hNest j).1 (by omega), le_min (hNest j).2.2 (by omega)⟩
  have hPos (j : Fin 2) : A.lower j < A.upper j := by
    have hp : T.lower ∈ T.finsetCells := by
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro k
      have hf := hFat k
      exact ⟨le_rfl, by omega⟩
    exact ((A.mem_finsetCells_iff _).mp
      (hull_contains a T q y (piece_subset_cells a T q y 0 (source_mem a T y hp))) j).1.trans_lt
        (((A.mem_finsetCells_iff _).mp
      (hull_contains a T q y (piece_subset_cells a T q y 0 (source_mem a T y hp))) j).2)
  rcases neighborhood_hull_gaps a T B q y D R hD hR hFat hQ hy hRoom 0 with h | h
  · let u := Function.update A.lower 0 (E.lower 0)
    refine ⟨u, ?_, ?_⟩
    · intro j
      by_cases hj : j = 0
      · subst j
        simpa only [u, Function.update_self] using
          And.intro (le_refl (E.lower 0)) (h.trans ((hPos 0).trans_le (hAE 0).2))
      · simpa only [u, Function.update_of_ne hj] using
          And.intro (hAE j).1 ((hPos j).trans_le (hAE j).2)
    · intro hu
      have hh := (((A.mem_finsetCells_iff _).mp (hull_contains a T q y hu)) 0).1
      simp only [u, Function.update_self] at hh
      exact (not_le_of_gt h) hh
  · let u := Function.update A.lower 0 (A.upper 0)
    refine ⟨u, ?_, ?_⟩
    · intro j
      by_cases hj : j = 0
      · subst j
        simpa only [u, Function.update_self] using
          And.intro ((hAE 0).1.trans (hPos 0).le) h
      · simpa only [u, Function.update_of_ne hj] using
          And.intro (hAE j).1 ((hPos j).trans_le (hAE j).2)
    · intro hu
      have hh := (((A.mem_finsetCells_iff _).mp (hull_contains a T q y hu)) 0).2
      simp only [u, Function.update_self] at hh
      exact (lt_irrefl _) hh

theorem neighborhood_exposed_frontier (a : ℕ) (T B : HalfOpenLatticeBox 2)
    (q : Site 2) (y D R : ℤ) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    {u v : Site 2} (hu : u ∈ B.cells \ (cells a T q y : Set (Site 2)))
    (hv : v ∈ cells a T q y) (hUV : LatticeUnitAdjacent u v) :
    u ∈ (clippedNeighborhood B T (D + R)).cells \ (cells a T q y : Set (Site 2)) := by
  refine ⟨?_, hu.2⟩
  have hvH := ((hull a T q y).mem_finsetCells_iff _).mp (hull_contains a T q y hv)
  obtain ⟨axis, hs, he⟩ := hUV
  intro j
  have hb := hull_local_bound a T q y D R hD hR hFat hQ hy j
  have hvj := hvH j
  have hd : T.lower j - (D + R) - 1 ≤ u j ∧ u j < T.upper j + (D + R) + 1 := by
    by_cases hj : j = axis
    · subst j
      rcases hs with hs | hs <;> omega
    · rw [he j hj]
      omega
  exact ⟨max_le (hu.1 j).1 hd.1, lt_min (hu.1 j).2 hd.2⟩

/-- Complete finite-family exterior connectivity, with all collars
derived from the actual bounded escape geometry and source separation. -/
theorem separated_escapes_exterior_connected {ι : Type} (I : Finset ι)
    (a : ℕ) (ha : 0 < a) (B : HalfOpenLatticeBox 2) (T : ι → HalfOpenLatticeBox 2)
    (q : ι → Site 2) (y : ι → ℤ) (D R : ℤ)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hT : ∀ i ∈ I, (T i).IsNestedIn B)
    (hFat : ∀ i ∈ I, ∀ j, (a : ℤ) ≤ (T i).upper j - (T i).lower j)
    (hQInside : ∀ i ∈ I, ∀ j, B.lower j < q i j ∧ q i j + (a : ℤ) < B.upper j)
    (hyInside : ∀ i ∈ I, B.lower 1 ≤ y i ∧ y i + (a : ℤ) ≤ B.upper 1)
    (hQ : ∀ i ∈ I, ∀ j, |q i j - (T i).lower j| ≤ D)
    (hy : ∀ i ∈ I, |y i - (T i).lower 1| ≤ R)
    (hRoom : ∀ i ∈ I, ∀ j, (T i).upper j - (T i).lower j + 2 * (D + R) < B.upper j - B.lower j)
    (hSep : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ∃ j,
      (T i).upper j + 2 * (D + R) + 1 ≤ (T k).lower j ∨
        (T k).upper j + 2 * (D + R) + 1 ≤ (T i).lower j) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ {u | ∃ i ∈ I, u ∈ cells a (T i) (q i) (y i)}) := by
  classical
  let collar (i : ι) := (clippedNeighborhood B (T i) (D + R)).cells \
    (cells a (T i) (q i) (y i) : Set (Site 2))
  apply regionPathConnected_remove_nodes_with_collars
    (fun u v ⟨j, hs, he⟩ => ⟨j, hs.symm, fun k hk => (he k hk).symm⟩)
    I (fun i => (cells a (T i) (q i) (y i) : Set (Site 2))) collar
  · intro u v hu hv
    exact B.unit_connected hu hv
  · intro i hi
    exact neighborhood_exterior_connected a ha (T i) B (q i) (y i) D R
      (hT i hi) (hFat i hi) (hQInside i hi) (hyInside i hi) hD hR (hQ i hi) (hy i hi) (hRoom i hi)
  · intro i hi
    exact neighborhood_exterior_nonempty a ha (T i) B (q i) (y i) D R
      (hT i hi) (hFat i hi) (hQInside i hi) (hyInside i hi) hD hR (hQ i hi) (hy i hi) (hRoom i hi)
  · intro i hi u hu
    have hEB := (clippedNeighborhood_nested B (T i) (D + R) (by omega) (hT i hi)).2
    refine ⟨fun j => ⟨(hEB j).1.trans (hu.1 j).1, (hu.1 j).2.trans_le (hEB j).2.2⟩, ?_⟩
    rintro ⟨k, hk, huk⟩
    by_cases he : i = k
    · subst k
      exact hu.2 huk
    obtain ⟨j, hs | hs⟩ := hSep i hi k hk he
    · have hj := hu.1 j
      have hb := min_le_right (B.upper j) ((T i).upper j + (D + R) + 1)
      have hkH := ((hull a (T k) (q k) (y k)).mem_finsetCells_iff _).mp
        (hull_contains a (T k) (q k) (y k) huk) j
      have hkB := hull_local_bound a (T k) (q k) (y k) D R hD hR (hFat k hk) (hQ k hk) (hy k hk) j
      change _ ∧ u j < min (B.upper j) ((T i).upper j + (D + R) + 1) at hj
      omega
    · have hj := hu.1 j
      have hb := le_max_right (B.lower j) ((T i).lower j - (D + R) - 1)
      have hkH := ((hull a (T k) (q k) (y k)).mem_finsetCells_iff _).mp
        (hull_contains a (T k) (q k) (y k) huk) j
      have hkB := hull_local_bound a (T k) (q k) (y k) D R hD hR (hFat k hk) (hQ k hk) (hy k hk) j
      change max (B.lower j) ((T i).lower j - (D + R) - 1) ≤ u j ∧ _ at hj
      omega
  · intro i hi u v hu _ hv huv
    exact neighborhood_exposed_frontier a (T i) B (q i) (y i) D R hD hR (hFat i hi)
      (hQ i hi) (hy i hi) hu hv huv

end ContinuousRectangleTilings.TerminalEscapes

end

/-!
# Removing the inactive private columns after the terminal nodes

Private columns are strictly interior. Their actual one-cell annuli are
connected and avoid the previously removed escape pieces by literal
one-unit box separation. No clearance from these columns was required
while the terminal-node collars were removed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes



theorem column_collar_connected (Q : HalfOpenLatticeBox 2)
    (hPos : ∀ j, Q.lower j < Q.upper j) :
    RegionPathConnected LatticeUnitAdjacent ((columnCollarOuter Q).cells \ Q.cells) := by
  have hNest : Q.IsNestedIn (columnCollarOuter Q) :=
    fun j => ⟨by dsimp [columnCollarOuter]; omega, (hPos j).le, by dsimp [columnCollarOuter]; omega⟩
  intro u v hu hv
  have hu' : u ∈ (columnCollarOuter Q).finsetCells \ Q.finsetCells :=
    Finset.mem_sdiff.mpr ⟨((columnCollarOuter Q).mem_finsetCells_iff _).mpr hu.1,
      fun h => hu.2 ((Q.mem_finsetCells_iff _).mp h)⟩
  have hv' : v ∈ (columnCollarOuter Q).finsetCells \ Q.finsetCells :=
    Finset.mem_sdiff.mpr ⟨((columnCollarOuter Q).mem_finsetCells_iff _).mpr hv.1,
      fun h => hv.2 ((Q.mem_finsetCells_iff _).mp h)⟩
  have hp := shell_unit_connected (columnCollarOuter Q) Q hNest hPos 0 1 (by decide)
    false false (by change Q.lower 0 - 1 < Q.lower 0; omega)
      (by change Q.lower 1 - 1 < Q.lower 1; omega) u v hu' hv'
  apply Relation.ReflTransGen.mono ?_ hp
  intro x z h
  have hx := Finset.mem_sdiff.mp h.1
  have hz := Finset.mem_sdiff.mp h.2.1
  exact ⟨⟨((columnCollarOuter Q).mem_finsetCells_iff _).mp hx.1,
      fun h => hx.2 ((Q.mem_finsetCells_iff _).mpr h)⟩,
    ⟨((columnCollarOuter Q).mem_finsetCells_iff _).mp hz.1,
      fun h => hz.2 ((Q.mem_finsetCells_iff _).mpr h)⟩, h.2.2⟩

theorem column_collar_nonempty (Q : HalfOpenLatticeBox 2)
    (hPos : ∀ j, Q.lower j < Q.upper j) :
    ((columnCollarOuter Q).cells \ Q.cells).Nonempty := by
  let u := Function.update Q.lower 0 (Q.lower 0 - 1)
  refine ⟨u, ?_, ?_⟩
  · intro j
    by_cases hj : j = 0
    · subst j
      simp only [u, Function.update_self]
      change Q.lower 0 - 1 ≤ Q.lower 0 - 1 ∧ Q.lower 0 - 1 < Q.upper 0 + 1
      have hh := hPos 0
      omega
    · simp only [u, Function.update_of_ne hj]
      change Q.lower j - 1 ≤ Q.lower j ∧ Q.lower j < Q.upper j + 1
      have hh := hPos j
      omega
  · intro hu
    have hh := (hu 0).1
    simp only [u, Function.update_self] at hh
    omega

theorem column_collar_avoids (Q T : HalfOpenLatticeBox 2) (hSep : Q.SeparatedBy T 1) :
    Disjoint (columnCollarOuter Q).cells T.cells := by
  obtain ⟨j, h | h⟩ := hSep
  all_goals
    apply Set.disjoint_left.mpr
    intro u hu hv
    have hq := hu j
    have ht := hv j
    change Q.lower j - 1 ≤ u j ∧ u j < Q.upper j + 1 at hq
    omega

theorem column_exposed_frontier (B Q : HalfOpenLatticeBox 2) {u v : Site 2}
    (hu : u ∈ B.cells \ Q.cells) (hv : v ∈ Q.cells) (hUV : LatticeUnitAdjacent u v) :
    u ∈ (columnCollarOuter Q).cells \ Q.cells := by
  refine ⟨?_, hu.2⟩
  obtain ⟨axis, hs, he⟩ := hUV
  intro j
  have hj := hv j
  change Q.lower j - 1 ≤ u j ∧ u j < Q.upper j + 1
  by_cases heq : j = axis
  · subst j
    rcases hs with hs | hs <;> omega
  · rw [he j heq]
    omega

/-- The second, column-removal phase of the actual slice construction.
The active terminal pieces may touch the ambient boundary. The private
column footprints are removed only after those pieces, and every local
avoidance fact is proved from separation of literal rectangles. -/
theorem escapes_and_columns_exterior_connected {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (a : ℕ) (B : HalfOpenLatticeBox 2) (T : ι → HalfOpenLatticeBox 2)
    (q : ι → Site 2) (y : ι → ℤ) (Q : κ → HalfOpenLatticeBox 2)
    (hEscapes : RegionPathConnected LatticeUnitAdjacent
      (B.cells \ {u | ∃ i ∈ I, u ∈ cells a (T i) (q i) (y i)}))
    (hInside : ∀ j ∈ J, ∀ k, B.lower k < (Q j).lower k ∧ (Q j).upper k < B.upper k)
    (hPos : ∀ j ∈ J, ∀ k, (Q j).lower k < (Q j).upper k)
    (hColumns : (J : Set κ).Pairwise fun i j => (Q i).SeparatedBy (Q j) 1)
    (hForeign : ∀ j ∈ J, ∀ i ∈ I, ∀ k : Fin 3, (Q j).SeparatedBy (piece a (T i) (q i) (y i) k) 1) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ({u | ∃ i ∈ I, u ∈ cells a (T i) (q i) (y i)} ∪
        {u | ∃ j ∈ J, u ∈ (Q j).cells})) := by
  classical
  let U := B.cells \ {u | ∃ i ∈ I, u ∈ cells a (T i) (q i) (y i)}
  let collar (j : κ) := (columnCollarOuter (Q j)).cells \ (Q j).cells
  have hSafe (j : κ) (hj : j ∈ J) : collar j ⊆ U \ {u | ∃ k ∈ J, u ∈ (Q k).cells} := by
    intro u hu
    have hAmbient : u ∈ B.cells := by
      intro k
      have huj := hu.1 k
      have hm := hInside j hj k
      change (Q j).lower k - 1 ≤ u k ∧ u k < (Q j).upper k + 1 at huj
      omega
    refine ⟨⟨hAmbient, ?_⟩, ?_⟩
    · rintro ⟨i, hi, hui⟩
      obtain ⟨k, _, huk⟩ := Finset.mem_biUnion.mp hui
      exact Set.disjoint_left.mp (column_collar_avoids (Q j) _ (hForeign j hj i hi k))
        hu.1 (((piece a (T i) (q i) (y i) k).mem_finsetCells_iff _).mp huk)
    · rintro ⟨k, hk, huk⟩
      by_cases he : j = k
      · subst k
        exact hu.2 huk
      · exact Set.disjoint_left.mp (column_collar_avoids (Q j) (Q k) (hColumns hj hk he)) hu.1 huk
  have hp := regionPathConnected_remove_nodes_with_collars
    (fun u v ⟨j, hs, he⟩ => ⟨j, hs.symm, fun k hk => (he k hk).symm⟩)
    J (fun j => (Q j).cells) collar hEscapes
    (fun j hj => column_collar_connected (Q j) (hPos j hj))
    (fun j hj => column_collar_nonempty (Q j) (hPos j hj)) hSafe
    (fun j _ u v hu _ hv huv => column_exposed_frontier B (Q j) ⟨hu.1.1, hu.2⟩ hv huv)
  have hEq : U \ {u | ∃ j ∈ J, u ∈ (Q j).cells} =
      B.cells \ ({u | ∃ i ∈ I, u ∈ cells a (T i) (q i) (y i)} ∪
        {u | ∃ j ∈ J, u ∈ (Q j).cells}) := by
    ext u
    simp only [U, Set.mem_diff, Set.mem_union]
    tauto
  rwa [hEq] at hp

/-- Concrete finite terminal-and-column exterior theorem. Every
connectivity input of the preceding two removal phases is now discharged
from local bounds, source-room separation and literal column clearance. -/
theorem separated_escapes_and_columns_exterior_connected {ι κ : Type}
    (I : Finset ι) (J : Finset κ) (a : ℕ) (ha : 0 < a)
    (B : HalfOpenLatticeBox 2) (T : ι → HalfOpenLatticeBox 2)
    (q : ι → Site 2) (y : ι → ℤ) (D R : ℤ) (Q : κ → HalfOpenLatticeBox 2)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hT : ∀ i ∈ I, (T i).IsNestedIn B)
    (hFat : ∀ i ∈ I, ∀ j, (a : ℤ) ≤ (T i).upper j - (T i).lower j)
    (hQInside : ∀ i ∈ I, ∀ j, B.lower j < q i j ∧ q i j + (a : ℤ) < B.upper j)
    (hyInside : ∀ i ∈ I, B.lower 1 ≤ y i ∧ y i + (a : ℤ) ≤ B.upper 1)
    (hQ : ∀ i ∈ I, ∀ j, |q i j - (T i).lower j| ≤ D)
    (hy : ∀ i ∈ I, |y i - (T i).lower 1| ≤ R)
    (hRoom : ∀ i ∈ I, ∀ j, (T i).upper j - (T i).lower j + 2 * (D + R) < B.upper j - B.lower j)
    (hSep : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ∃ j,
      (T i).upper j + 2 * (D + R) + 1 ≤ (T k).lower j ∨
        (T k).upper j + 2 * (D + R) + 1 ≤ (T i).lower j)
    (hInside : ∀ j ∈ J, ∀ k, B.lower k < (Q j).lower k ∧ (Q j).upper k < B.upper k)
    (hPos : ∀ j ∈ J, ∀ k, (Q j).lower k < (Q j).upper k)
    (hColumns : (J : Set κ).Pairwise fun i j => (Q i).SeparatedBy (Q j) 1)
    (hForeign : ∀ j ∈ J, ∀ i ∈ I, ∀ k : Fin 3, (Q j).SeparatedBy (piece a (T i) (q i) (y i) k) 1) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ({u | ∃ i ∈ I, u ∈ cells a (T i) (q i) (y i)} ∪
        {u | ∃ j ∈ J, u ∈ (Q j).cells})) := by
  exact escapes_and_columns_exterior_connected I J a B T q y Q
    (separated_escapes_exterior_connected I a ha B T q y D R hD hR hT hFat hQInside hyInside hQ hy hRoom hSep)
    hInside hPos hColumns hForeign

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

/-- Simultaneously active prisms cannot be separated in the normal
coordinate. Their actual physical separation is therefore transverse. -/
theorem tailPrismBox_projected_separation (A B : HalfOpenLatticeBox 2)
    (s t : ℤ) (hA hB : ℕ) (gap z : ℤ) (hGap : 0 ≤ gap)
    (hzA : s ≤ z ∧ z < s + (hA : ℤ)) (hzB : t ≤ z ∧ z < t + (hB : ℤ))
    (hSep : (tailPrismBox s hA A).SeparatedBy (tailPrismBox t hB B) gap) :
    A.SeparatedBy B gap := by
  obtain ⟨j, hj⟩ := hSep
  refine Fin.cases ?_ (fun k hk => ⟨k, hk⟩) j hj
  intro h
  change s + (hA : ℤ) + gap ≤ t ∨ t + (hB : ℤ) + gap ≤ s at h
  rcases h with h | h <;> omega

namespace PrivateWrapper

theorem localArena_slice {κ : Type} (a : ℕ) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ) (i : κ) (z : ℤ) (p : Site 2) :
    liftSite z p ∈ localArena a T q y start height i ↔
      start i ≤ z ∧ z < start i + (height i : ℤ) ∧ p ∈ cells a (T i) (q i) (y i) := by
  simp only [localArena, mem_tailPrismCells, liftSite, Fin.cons_zero, Fin.cons_succ]

theorem coreArena_slice_outside_common {κ : Type} [Fintype κ]
    (a : ℕ) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s z : ℤ)
    (hz : z < level ∨ level + (length : ℤ) ≤ z) (p : Site 2) :
    liftSite z p ∈ coreArena a q start height level length left right s ↔
      ∃ i, columnStart start level i ≤ z ∧
        z < columnStart start level i + (columnHeight start height level length i : ℤ) ∧
          p ∈ (square a (q i)).finsetCells := by
  classical
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    cases i with
    | inl i => exact ⟨i, (tailPrismBox_slice _ _ _ _ _).mp hi⟩
    | inr i =>
      cases i with
      | inl i =>
        have hh := (tailPrismBox_slice level length (PrivateColumnComb.stem a (q i) s) z p).mp hi
        rcases hz with hz | hz <;> omega
      | inr i =>
        have hh := (tailPrismBox_slice level length (PrivateColumnComb.spine a left right s) z p).mp hi
        rcases hz with hz | hz <;> omega
  · rintro ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, (tailPrismBox_slice _ _ _ _ _).mpr hi⟩

/-- Away from the common joining interval, the actual wrapper consists
exactly of active local escapes and active literal private columns. -/
theorem arena_slice_outside_common {κ : Type} [Fintype κ]
    (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s z : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hz : z < level ∨ level + (length : ℤ) ≤ z) :
    {p | liftSite z p ∈ arena a T q y start height level length left right s} =
      {p | ∃ i, start i ≤ z ∧ z < start i + (height i : ℤ) ∧ p ∈ cells a (T i) (q i) (y i)} ∪
        {p | ∃ i, columnStart start level i ≤ z ∧
          z < columnStart start level i + (columnHeight start height level length i : ℤ) ∧
            p ∈ (square a (q i)).finsetCells} := by
  classical
  ext p
  rw [Set.mem_setOf_eq, arena_eq a T q y start height level length left right s hOrdered hX,
    Finset.mem_union, coreArena_slice_outside_common a q start height level length left right s z hz p]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, localArena_slice, Set.mem_union,
    Set.mem_setOf_eq]
  exact or_comm

end PrivateWrapper
end ContinuousRectangleTilings

end

/-! Connected literal wrapper slices outside the common joining band. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours







theorem arena_slice_active_inactive {κ : Type} [Fintype κ]
    (a : ℕ) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s z : ℤ)
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hz : z < level ∨ level + (length : ℤ) ≤ z) :
    {p | liftSite z p ∈ arena a T q y start height level length left right s} =
      {p | ∃ i ∈ activeNative start height z, p ∈ cells a (T i) (q i) (y i)} ∪
        {p | ∃ i ∈ inactiveColumn start height level length z, p ∈ (square a (q i)).cells} := by
  classical
  rw [arena_slice_outside_common a T q y start height level length left right s z hOrdered hX hz]
  ext p
  constructor
  · rintro (⟨i, hl, hu, hp⟩ | ⟨i, hl, hu, hp⟩)
    · exact Or.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hu⟩, hp⟩
    · by_cases hi : i ∈ activeNative start height z
      · exact Or.inl ⟨i, hi, piece_subset_cells a (T i) (q i) (y i) 2 (target_mem a (T i) (q i) (y i) hp)⟩
      · exact Or.inr ⟨i, Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hu⟩, hi⟩, ((square a (q i)).mem_finsetCells_iff _).mp hp⟩
  · rintro (⟨i, hi, hp⟩ | ⟨i, hi, hp⟩)
    · have hn := (Finset.mem_filter.mp hi).2
      exact Or.inl ⟨i, hn.1, hn.2, hp⟩
    · have hn := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      exact Or.inr ⟨i, hn.1, hn.2, ((square a (q i)).mem_finsetCells_iff _).mpr hp⟩

/-- A genuine exterior path theorem for the literal constructed wrapper.
Normal lengths need no bound: only simultaneously active source rooms
must be separated, and physical three-dimensional separation proves the
needed transverse separation on each actual slice. -/
theorem exterior_slice_connected_outside_common {κ : Type} [Fintype κ]
    (a : ℕ) (ha : 0 < a) (B : HalfOpenLatticeBox 2)
    (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s z D R : ℤ)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hT : ∀ i, (T i).IsNestedIn B)
    (hFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j)
    (hSourceX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hQInside : ∀ i j, B.lower j < q i j ∧ q i j + (a : ℤ) < B.upper j)
    (hyInside : ∀ i, B.lower 1 ≤ y i ∧ y i + (a : ℤ) ≤ B.upper 1)
    (hQ : ∀ i j, |q i j - (T i).lower j| ≤ D)
    (hy : ∀ i, |y i - (T i).lower 1| ≤ R)
    (hRoom : ∀ i j, (T i).upper j - (T i).lower j + 2 * (D + R) < B.upper j - B.lower j)
    (hPhysical : Pairwise fun i k =>
      (tailPrismBox (start i) (height i) (T i)).SeparatedBy
        (tailPrismBox (start k) (height k) (T k)) (2 * (D + R) + 1))
    (hColumns : Pairwise fun i k => (square a (q i)).SeparatedBy (square a (q k)) 1)
    (hForeign : ∀ i k, i ≠ k → ∀ j : Fin 3,
      (piece a (T i) (q i) (y i) j).SeparatedBy (square a (q k)) 1)
    (hz : z < level ∨ level + (length : ℤ) ≤ z) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right s}) := by
  classical
  have hOrd (i : κ) (j : Fin 2) : (T i).lower j ≤ (T i).upper j := (hT i j).2.1
  rw [arena_slice_active_inactive a T q y start height level length left right s z hOrd hSourceX hz]
  apply separated_escapes_and_columns_exterior_connected
    (activeNative start height z) (inactiveColumn start height level length z)
    a ha B T q y D R (fun i => square a (q i)) hD hR
    (fun i _ => hT i) (fun i _ => hFat i) (fun i _ => hQInside i)
    (fun i _ => hyInside i) (fun i _ => hQ i) (fun i _ => hy i) (fun i _ => hRoom i)
  · intro i hi k hk hik
    have hzi := (Finset.mem_filter.mp hi).2
    have hzk := (Finset.mem_filter.mp hk).2
    simpa only [HalfOpenLatticeBox.SeparatedBy, add_assoc] using
      tailPrismBox_projected_separation (T i) (T k) (start i) (start k) (height i) (height k)
      (2 * (D + R) + 1) z (by omega) hzi hzk (hPhysical hik)
  · intro i _ j
    exact hQInside i j
  · intro i _ j
    have hp := Int.natCast_pos.mpr ha
    change q i j < q i j + (a : ℤ)
    omega
  · intro i _ k _ hik
    exact hColumns hik
  · intro k hk i hi j
    have hki : i ≠ k := by
      intro he
      subst k
      exact (Finset.mem_sdiff.mp hk).2 hi
    obtain ⟨axis, hs⟩ := hForeign i k hki j
    exact ⟨axis, hs.symm⟩

end ContinuousRectangleTilings.PrivateWrapper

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

/-! Literal common-spine slice readback and its planar exterior paths. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

namespace PrivateColumnComb

theorem branch_mem_split (a : ℕ) (ha : 0 < a) (q : Site 2) (left right s : ℤ)
    (hSpan : left ≤ q 0 ∧ q 0 + (a : ℤ) ≤ right)
    (hY : q 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q 1)
    (p : Site 2) (hp : p ∈ (CombPlacement.branch a (q 0) (q 1) s).finsetCells) :
    p ∈ (square a q).finsetCells ∨ p ∈ (stem a q s).finsetCells ∨ p ∈ (spine a left right s).finsetCells := by
  have hh := ((CombPlacement.branch a (q 0) (q 1) s).mem_finsetCells_iff _).mp hp
  have hx : q 0 ≤ p 0 ∧ p 0 < q 0 + (a : ℤ) := hh 0
  have hy : min (q 1) s ≤ p 1 ∧ p 1 < max (q 1) s + (a : ℤ) := hh 1
  have mk (R : HalfOpenLatticeBox 2) (h0 : R.lower 0 ≤ p 0 ∧ p 0 < R.upper 0)
      (h1 : R.lower 1 ≤ p 1 ∧ p 1 < R.upper 1) : p ∈ R.finsetCells := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff]
    intro j
    fin_cases j
    · exact h0
    · exact h1
  have ha' := Int.natCast_pos.mpr ha
  rcases hY with hY | hY
  · have hqs : q 1 ≤ s := by omega
    rw [min_eq_left hqs, max_eq_right hqs] at hy
    by_cases hQ : p 1 < q 1 + (a : ℤ)
    · exact Or.inl (mk _ hx ⟨hy.1, hQ⟩)
    · by_cases hS : p 1 < s
      · apply Or.inr ∘ Or.inl
        apply mk
        · simpa only [stem, if_pos hY] using hx
        · change (stem a q s).lower 1 ≤ p 1 ∧ p 1 < (stem a q s).upper 1
          simp only [stem, if_pos hY]
          exact ⟨by change q 1 + (a : ℤ) ≤ p 1; omega, hS⟩
      · exact Or.inr (Or.inr (mk _ ⟨hSpan.1.trans hx.1, hx.2.trans_le hSpan.2⟩
          ⟨by change s ≤ p 1; omega, hy.2⟩))
  · have hqs : s ≤ q 1 := by omega
    have hNot : ¬q 1 + (a : ℤ) ≤ s := by omega
    rw [min_eq_right hqs, max_eq_left hqs] at hy
    by_cases hS : p 1 < s + (a : ℤ)
    · exact Or.inr (Or.inr (mk _ ⟨hSpan.1.trans hx.1, hx.2.trans_le hSpan.2⟩ ⟨hy.1, hS⟩))
    · by_cases hQ : p 1 < q 1
      · apply Or.inr ∘ Or.inl
        apply mk
        · simpa only [stem, if_neg hNot] using hx
        · change (stem a q s).lower 1 ≤ p 1 ∧ p 1 < (stem a q s).upper 1
          simp only [stem, if_neg hNot]
          exact ⟨by change s + (a : ℤ) ≤ p 1; omega, hQ⟩
      · exact Or.inl (mk _ hx ⟨by change q 1 ≤ p 1; omega, hy.2⟩)

theorem square_subset_branch (a : ℕ) (q : Site 2) (s : ℤ) :
    (square a q).finsetCells ⊆ (CombPlacement.branch a (q 0) (q 1) s).finsetCells := by
  intro p hp
  have hh := ((square a q).mem_finsetCells_iff _).mp hp
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · exact hh 0
  · have h := hh 1
    change q 1 ≤ p 1 ∧ p 1 < q 1 + (a : ℤ) at h
    change min (q 1) s ≤ p 1 ∧ p 1 < max (q 1) s + (a : ℤ)
    have hm := le_max_left (q 1) s
    exact ⟨(min_le_left _ _).trans h.1, by omega⟩

theorem stem_subset_branch (a : ℕ) (q : Site 2) (s : ℤ) :
    (stem a q s).finsetCells ⊆ (CombPlacement.branch a (q 0) (q 1) s).finsetCells := by
  intro p hp
  have hx := stem_xbounds a q s p hp
  have hy := (((stem a q s).mem_finsetCells_iff _).mp hp) 1
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · exact hx
  · have hminQ := min_le_left (q 1) s
    have hminS := min_le_right (q 1) s
    have hmaxQ := le_max_left (q 1) s
    have hmaxS := le_max_right (q 1) s
    have ha' := Int.natCast_nonneg a
    change min (q 1) s ≤ p 1 ∧ p 1 < max (q 1) s + (a : ℤ)
    by_cases h : q 1 + (a : ℤ) ≤ s
    · change (stem a q s).lower 1 ≤ p 1 ∧ p 1 < (stem a q s).upper 1 at hy
      simp only [stem, if_pos h] at hy
      change q 1 + (a : ℤ) ≤ p 1 ∧ p 1 < s at hy
      omega
    · simp only [stem, if_neg h] at hy
      change s + (a : ℤ) ≤ p 1 ∧ p 1 < q 1 at hy
      omega

end PrivateColumnComb

namespace PrivateWrapper

theorem coreArena_slice_in_common {κ : Type} [Fintype κ]
    (a : ℕ) (ha : 0 < a) (q : κ → Site 2) (start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s z : ℤ)
    (hz : level ≤ z ∧ z < level + (length : ℤ))
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hY : ∀ i, q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1) :
    {p | liftSite z p ∈ coreArena a q start height level length left right s} =
      (PrivateColumnComb.planarCells a q left right s : Set (Site 2)) := by
  classical
  ext p
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    cases i with
    | inl i =>
      have hp := (tailPrismBox_slice _ _ _ _ _).mp hi
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        PrivateColumnComb.square_subset_branch a (q i) s hp.2.2⟩)
    | inr i =>
      cases i with
      | inl i =>
        have hp := (tailPrismBox_slice _ _ _ _ _).mp hi
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          PrivateColumnComb.stem_subset_branch a (q i) s hp.2.2⟩)
      | inr i => exact Finset.mem_union_right _ ((tailPrismBox_slice _ _ _ _ _).mp hi).2.2
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      rcases PrivateColumnComb.branch_mem_split a ha (q i) left right s (hSpan i) (hY i) p hi with h | h | h
      · have hn := column_contains_common start height level length i
        exact Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _, (tailPrismBox_slice _ _ _ _ _).mpr
          ⟨hn.1.trans hz.1, hz.2.trans_le hn.2, h⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨.inr (.inl i), Finset.mem_univ _, (tailPrismBox_slice _ _ _ _ _).mpr ⟨hz.1, hz.2, h⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨.inr (.inr ()), Finset.mem_univ _, (tailPrismBox_slice _ _ _ _ _).mpr ⟨hz.1, hz.2, h⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨.inr (.inr ()), Finset.mem_univ _, (tailPrismBox_slice _ _ _ _ _).mpr ⟨hz.1, hz.2, h⟩⟩

theorem arena_slice_in_common {κ : Type} [Fintype κ]
    (a : ℕ) (ha : 0 < a) (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s z : ℤ)
    (hz : level ≤ z ∧ z < level + (length : ℤ))
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hSourceX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hCommon : ∀ i, start i + (height i : ℤ) ≤ level ∨ level + (length : ℤ) ≤ start i)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hY : ∀ i, q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1) :
    {p | liftSite z p ∈ arena a T q y start height level length left right s} =
      (PrivateColumnComb.planarCells a q left right s : Set (Site 2)) := by
  classical
  rw [← coreArena_slice_in_common a ha q start height level length left right s z hz hSpan hY]
  ext p
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, arena_eq a T q y start height level length left right s hOrdered hSourceX,
    Finset.mem_union]
  constructor
  · rintro (h | h)
    · exact h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      have hn := (localArena_slice a T q y start height i z p).mp hi
      rcases hCommon i with h | h <;> omega
  · exact Or.inl

/-- The actual wrapper has a connected planar exterior at every common
spine height, by the explicit free-ray proof for its exact comb slice. -/
theorem exterior_slice_connected_in_common {κ : Type} [Fintype κ]
    (a : ℕ) (ha : 0 < a) (B : HalfOpenLatticeBox 2)
    (T : κ → HalfOpenLatticeBox 2) (q : κ → Site 2)
    (y start : κ → ℤ) (height : κ → ℕ) (level : ℤ) (length : ℕ) (left right s z : ℤ)
    (hz : level ≤ z ∧ z < level + (length : ℤ))
    (hOrdered : ∀ i j, (T i).lower j ≤ (T i).upper j)
    (hSourceX : ∀ i, (T i).upper 0 ≤ q i 0 ∨ q i 0 + (a : ℤ) ≤ (T i).lower 0)
    (hCommon : ∀ i, start i + (height i : ℤ) ≤ level ∨ level + (length : ℤ) ≤ start i)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hY : ∀ i, q i 1 + (a : ℤ) ≤ s ∨ s + (a : ℤ) ≤ q i 1)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (hQ : ∀ i, B.lower 1 < q i 1 ∧ q i 1 + (a : ℤ) < B.upper 1)
    (hS : B.lower 1 < s ∧ s + (a : ℤ) < B.upper 1) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right s}) := by
  rw [arena_slice_in_common a ha T q y start height level length left right s z hz hOrdered hSourceX hCommon hSpan hY]
  intro p r hp hr
  have hp' : p ∈ B.finsetCells \ PrivateColumnComb.planarCells a q left right s :=
    Finset.mem_sdiff.mpr ⟨(B.mem_finsetCells_iff _).mpr hp.1, hp.2⟩
  have hr' : r ∈ B.finsetCells \ PrivateColumnComb.planarCells a q left right s :=
    Finset.mem_sdiff.mpr ⟨(B.mem_finsetCells_iff _).mpr hr.1, hr.2⟩
  have hPath := PrivateColumnComb.planar_exterior_connected a ha q left right s B
    hSpan hLeft hWidth hQ hS p hp' r hr'
  apply Relation.ReflTransGen.mono ?_ hPath
  intro u v h
  have hu := Finset.mem_sdiff.mp h.1
  have hv := Finset.mem_sdiff.mp h.2.1
  exact ⟨⟨(B.mem_finsetCells_iff _).mp hu.1, hu.2⟩,
    ⟨(B.mem_finsetCells_iff _).mp hv.1, hv.2⟩, h.2.2⟩

end PrivateWrapper
end ContinuousRectangleTilings

end

/-! Every literal normal slice of the independently ended collector has
connected planar exterior. A common actual backbone witnesses nonemptiness. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours RodTerminalEscapes PrivateColumnPlacement

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}

theorem SelectedPlacement.all_slices_connected_edges_p2mProof_99e29e6bb85c
    (h : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)
    (left right : ℤ)
    (hSpan : ∀ i, left ≤ q i 0 ∧ q i 0 + (a : ℤ) ≤ right)
    (hLeft : B.lower 0 < left) (hWidth : left < right)
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * radius N K M width a gap margin < B.upper j - B.lower j) :
    ∀ z, RegionPathConnected LatticeUnitAdjacent
      (B.cells \ {p | liftSite z p ∈ arena a T q y start height level length left right spineY}) := by
  let D : ℤ := (lookupWidth N (N + K) M width a gap : ℤ) + margin
  let Rnear : ℤ := reach N M a a gap
  have hRad : radius N K M width a gap margin = D + Rnear := rfl
  have hMargin' : (0 : ℤ) < margin := Int.natCast_pos.mpr hMargin
  have hGap' : (1 : ℤ) ≤ gap := Int.ofNat_le.mpr hGap
  have hOrd (i : κ) (j : Fin 2) := (h.sourceInside i j).2.1
  have hQInside (i : κ) (j : Fin 2) : B.lower j < q i j ∧ q i j + (a : ℤ) < B.upper j := by
    have hh := h.native.columns i (Finset.mem_univ _) j
    constructor <;> omega
  have hyInside (i : κ) : B.lower 1 ≤ y i ∧ y i + (a : ℤ) ≤ B.upper 1 := by
    have hh := h.native.escape.inside i (Finset.mem_univ _) 1 1
    exact hh
  have hCommon (i : κ) : start i + (height i : ℤ) ≤ level ∨ level + (length : ℤ) ≤ start i := by
    rcases h.commonNative i with hc | hc
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hY (i : κ) : q i 1 + (a : ℤ) ≤ spineY ∨ spineY + (a : ℤ) ≤ q i 1 := by
    rcases h.spineColumns i with hc | hc
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  intro z
  by_cases hOutside : z < level ∨ level + (length : ℤ) ≤ z
  · apply exterior_slice_connected_outside_common a ha B T q y start height level length
      left right spineY z D Rnear (by dsimp [D]; positivity)
      (reach_nonneg _ _ _ _ _ h.periodPositive) h.sourceInside h.sourceFat h.sourceX hQInside hyInside
      (fun i j => (h.native.columns i (Finset.mem_univ _) j).2.2.1)
      (fun i => h.native.escape.near i (Finset.mem_univ _))
    · intro i j
      have hw := h.sourceWidth i j
      have hl := hLateral j
      rw [hRad] at hl
      omega
    · intro i k hik
      obtain ⟨axis, hs | hs⟩ := h.sourceSeparation hik
      · exact ⟨axis, Or.inl (by rw [hRad] at hs; omega)⟩
      · exact ⟨axis, Or.inr (by rw [hRad] at hs; omega)⟩
    · intro i k hik
      refine ⟨0, ?_⟩
      have hh := h.native.columnPair i (Finset.mem_univ _) k (Finset.mem_univ _) hik 0
      change q i 0 + (a : ℤ) + 1 ≤ q k 0 ∨ q k 0 + (a : ℤ) + 1 ≤ q i 0
      rcases hh with hh | hh
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · intro i k hik j
      obtain ⟨axis, hs | hs⟩ := h.native.escape.foreign i (Finset.mem_univ _) j k (Finset.mem_univ _) (Ne.symm hik)
      · exact ⟨axis, Or.inl (by omega)⟩
      · exact ⟨axis, Or.inr (by omega)⟩
    · exact hOutside
  · have hz : level ≤ z ∧ z < level + (length : ℤ) := by omega
    apply exterior_slice_connected_in_common a ha B T q y start height level length left
      right spineY z hz hOrd h.sourceX hCommon hSpan hY
    · exact hLeft
    · exact hWidth
    · exact fun i => hQInside i 1
    · have hl := h.spineLower
      have hu := h.spineUpper
      constructor <;> omega




end ContinuousRectangleTilings.PrivateWrapper

end

theorem solution : type_of% @ContinuousRectangleTilings.PrivateWrapper.SelectedPlacement.all_slices_connected_edges_p2mProof_99e29e6bb85c := @ContinuousRectangleTilings.PrivateWrapper.SelectedPlacement.all_slices_connected_edges_p2mProof_99e29e6bb85c
