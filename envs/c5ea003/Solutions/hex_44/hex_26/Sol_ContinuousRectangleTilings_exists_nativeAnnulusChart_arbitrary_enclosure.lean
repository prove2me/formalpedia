-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_nativeAnnulusChart_arbitrary_enclosure
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:55:24.570438+00:00
-- url     : https://prove2.me/submissions/4ae686f1-a046-4613-8086-951666ff2718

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_6c.hex_b6.Def_RectangleTilingsPrismConnectivity
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_32.hex_1c.Def_RectangleTilingsNativeCapAnnulus
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_0a.hex_2c.Def_RectangleTilingsLatticeShellConnectivity
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_a2.hex_76.Def_RectangleTilingsCombPlacement
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Theorems.hex_57.hex_80.Thm_ContinuousRectangleTilings_exists_wideMarkedExteriorGrid_free_axis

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

/-- The boundary-contact stump theorem with only numerical workspace
widths in place of any assumed hull topology. -/
theorem exterior_unit_connected_of_local_bound (a : ℕ) (ha : 0 < a)
    (T B : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQInside : ∀ j, B.lower j < q j ∧ q j + (a : ℤ) < B.upper j)
    (hyInside : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < B.upper j - B.lower j)
    (p r : Site 2) (hp : p ∈ exterior a T B q y) (hr : r ∈ exterior a T B q y) :
    Relation.ReflTransGen (RegionUnitAdjacent (exterior a T B q y)) p r := by
  apply exterior_unit_connected a ha T B q y hT hFat hQInside hyInside ?_ p r hp hr
  intro j
  have hb := hull_local_bound a T q y D R hD hR hFat hQ hy j
  have hw := hRoom j
  by_contra! hn
  omega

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















end ContinuousRectangleTilings.TerminalEscapePartition

end

/-! Literal lattice connectivity of a prism over a connected finite region. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes



theorem liftSite_adjacent (z : ℤ) {p q : Site 2} (h : LatticeUnitAdjacent p q) :
    LatticeUnitAdjacent (liftSite z p) (liftSite z q) := by
  obtain ⟨j, hj, he⟩ := h
  refine ⟨j.succ, ?_, ?_⟩
  · simpa only [liftSite, Fin.cons_succ] using hj
  · intro k
    refine Fin.cases (fun _ => rfl) (fun i hk => ?_) k
    change p i = q i
    exact he i (fun hi => hk (congrArg Fin.succ hi))

theorem prism_normal_path (start : ℤ) (height : ℕ) (hHeight : 0 < height)
    (U : Finset (Site 2)) (p : Site 3) (hp : p ∈ tailPrismCells start height U) :
    Relation.ReflTransGen (RegionUnitAdjacent (tailPrismCells start height U)) p
      (liftSite start (fun j => p j.succ)) := by
  let q : Site 2 := fun j => p j.succ
  let C := tailPrismBox start height (lineBox q q)
  have hP := (mem_tailPrismCells start height U p).mp hp
  have hPos : start < start + (height : ℤ) := by
    have hh : (0 : ℤ) < height := Int.natCast_pos.mpr hHeight
    omega
  have hSub : C.finsetCells ⊆ tailPrismCells start height U := by
    intro z hz
    rw [show C.finsetCells = tailPrismCells start height (lineBox q q).finsetCells from (tailPrismCells_box _ _ _).symm] at hz
    obtain ⟨hzL, hzU, hzQ⟩ := (mem_tailPrismCells _ _ _ z).mp hz
    have he : (fun j => z j.succ) = q := by
      funext j
      have hj := (((lineBox q q).mem_finsetCells_iff _).mp hzQ) j
      change min (q j) (q j) ≤ z j.succ ∧ z j.succ < max (q j) (q j) + 1 at hj
      rw [min_self, max_self] at hj
      omega
    exact (mem_tailPrismCells _ _ _ z).mpr ⟨hzL, hzU, he ▸ hP.2.2⟩
  have hpC : p ∈ C.finsetCells := by
    rw [show C.finsetCells = tailPrismCells start height (lineBox q q).finsetCells from (tailPrismCells_box _ _ _).symm]
    exact (mem_tailPrismCells _ _ _ p).mpr ⟨hP.1, hP.2.1, line_source_mem q q⟩
  have hqC : liftSite start q ∈ C.finsetCells := by
    rw [show C.finsetCells = tailPrismCells start height (lineBox q q).finsetCells from (tailPrismCells_box _ _ _).symm]
    apply (mem_tailPrismCells _ _ _ _).mpr
    refine ⟨by simp [liftSite], by simpa [liftSite] using hPos, ?_⟩
    simpa only [liftSite, Fin.cons_succ] using line_source_mem q q
  apply Relation.ReflTransGen.mono ?_ (C.unit_connected ((C.mem_finsetCells_iff _).mp hpC) ((C.mem_finsetCells_iff _).mp hqC))
  intro x z h
  exact ⟨hSub ((C.mem_finsetCells_iff _).mpr h.1), hSub ((C.mem_finsetCells_iff _).mpr h.2.1), h.2.2⟩

theorem prism_unit_connected (start : ℤ) (height : ℕ) (hHeight : 0 < height)
    (U : Finset (Site 2))
    (hConnected : ∀ p ∈ U, ∀ q ∈ U, Relation.ReflTransGen (RegionUnitAdjacent U) p q)
    (p r : Site 3) (hp : p ∈ tailPrismCells start height U) (hr : r ∈ tailPrismCells start height U) :
    Relation.ReflTransGen (RegionUnitAdjacent (tailPrismCells start height U)) p r := by
  have hp' := (mem_tailPrismCells _ _ _ _).mp hp
  have hr' := (mem_tailPrismCells _ _ _ _).mp hr
  have hPos : start < start + (height : ℤ) := by have hh : (0 : ℤ) < height := Int.natCast_pos.mpr hHeight; omega
  have hBase := hConnected (fun j => p j.succ) hp'.2.2 (fun j => r j.succ) hr'.2.2
  have hMid : Relation.ReflTransGen (RegionUnitAdjacent (tailPrismCells start height U))
      (liftSite start (fun j => p j.succ)) (liftSite start (fun j => r j.succ)) := by
    apply Relation.ReflTransGen.lift (liftSite start) ?_ hBase
    intro x z h
    refine ⟨?_, ?_, liftSite_adjacent start h.2.2⟩
    · apply (mem_tailPrismCells _ _ _ _).mpr
      exact ⟨by simp [liftSite], by simpa [liftSite] using hPos, by simpa [liftSite] using h.1⟩
    · apply (mem_tailPrismCells _ _ _ _).mpr
      exact ⟨by simp [liftSite], by simpa [liftSite] using hPos, by simpa [liftSite] using h.2.1⟩
  exact ((prism_normal_path start height hHeight U p hp).trans hMid).trans
    (Relation.ReflTransGen.symmetric (RegionUnitAdjacent.symm _) (prism_normal_path start height hHeight U r hr))

end ContinuousRectangleTilings.TerminalEscapes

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

/-! A cap annulus around one unchanged native escape has bounded complexity.
Its depth and emitting aperture do not depend on the number of native rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes





theorem nativeCapAnnulus_exact (start : ℤ) (height mesh : ℕ)
    (T E : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, T.lower j ≤ T.upper j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (mesh : ℤ) ≤ T.lower 0) :
    cohortCommonExterior (tailPrismBox start height E) Finset.univ
      (nativeCapObstacle start height mesh T q y) = nativeCapAnnulus start height mesh T E q y := by
  classical
  have hCover := TerminalEscapePartition.primitive_cover mesh T q y hT hX
  ext u
  simp only [cohortCommonExterior, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_univ, true_and, nativeCapObstacle, ← tailPrismCells_box,
    mem_tailPrismCells, nativeCapAnnulus, exterior]
  have hc : (∃ k, (fun j => u j.succ) ∈
      (TerminalEscapePartition.primitive mesh T q y k).finsetCells) ↔
      (fun j => u j.succ) ∈ cells mesh T q y := by
    rw [← hCover]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hl, hu, hE⟩, hNot⟩
    refine ⟨hl, hu, hE, ?_⟩
    intro hout
    obtain ⟨k, hk⟩ := hc.mpr hout
    exact hNot ⟨k, hl, hu, hk⟩
  · rintro ⟨hl, hu, hE, hOut⟩
    refine ⟨⟨hl, hu, hE⟩, ?_⟩
    rintro ⟨k, _, _, hk⟩
    exact hOut (hc.mp ⟨k, hk⟩)

theorem nativeCapAnnulus_connected (start : ℤ) (height mesh : ℕ)
    (hHeight : 0 < height) (hMesh : 0 < mesh)
    (T E : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ)
    (hT : T.IsNestedIn E) (hFat : ∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j)
    (hQInside : ∀ j, E.lower j < q j ∧ q j + (mesh : ℤ) < E.upper j)
    (hyInside : E.lower 1 ≤ y ∧ y + (mesh : ℤ) ≤ E.upper 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < E.upper j - E.lower j) :
    RegionPathConnected WireGridAdjacent (nativeCapAnnulus start height mesh T E q y : Set (Site 3)) := by
  intro u v hu hv
  have hPath := prism_unit_connected start height hHeight (exterior mesh T E q y)
    (fun p hp r hr => exterior_unit_connected_of_local_bound mesh hMesh T E q y D R hT hFat
      hQInside hyInside hD hR hQ hy hRoom p r hp hr) u v hu hv
  apply Relation.ReflTransGen.mono ?_ hPath
  rintro x z ⟨hx, hz, j, hStep, hOther⟩
  exact ⟨hx, hz, j, hStep.imp Eq.symm Eq.symm, hOther⟩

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

/-! A new outer enclosure may use the actual selected common grid phase.
The old native cuts remain literal, separated from the outer faces by
verified fat gaps or exact contact. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem exists_nativeAnnulusChart_arbitrary_enclosure_p2mProof_c8d776b26dfa (start : ℤ) (height mesh fat normalRoom sideRoom : ℕ)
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
    (hUpperGap : ∀ j, E.upper j = (hull mesh T q y).upper j ∨ (fat : ℤ) ≤ E.upper j - (hull mesh T q y).upper j) (hTGrid : HasRegularEndpoints B mesh T)
    (hQGrid : ∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ)))
    (hYGrid : RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ)))
    (hEWidth : ∀ j, (sideRoom : ℤ) ≤ E.upper j - E.lower j)
    (hCorner : ∀ j, if corner j then E.lower j + (sideRoom : ℤ) ≤ (hull mesh T q y).lower j
      else (hull mesh T q y).upper j + (sideRoom : ℤ) ≤ E.upper j) :
    ∃ C : ExteriorFatChart fat (nativeCapAnnulus start height mesh T E q y),
      C.count ≤ ((2 + 2 * 7) * (2 + 2 * 7)) ^ 3 ∧
      (∀ v, (C.cell v).IsGridCell
        (bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y))) ∧
      ∃ v : Fin C.count, (C.cell v).IsNestedIn (tailPrismBox start height E) ∧
        (if reflected then (C.cell v).lower 0 = start else (C.cell v).upper 0 = start + height) ∧
        (normalRoom : ℤ) ≤ (C.cell v).upper 0 - (C.cell v).lower 0 ∧
        (∀ j : Fin 2, (if corner j then (C.cell v).lower j.succ = E.lower j
          else (C.cell v).upper j.succ = E.upper j) ∧
          (sideRoom : ℤ) ≤ (C.cell v).upper j.succ - (C.cell v).lower j.succ) := by
  classical
  let A := tailPrismBox start height E
  let O := nativeCapObstacle start height mesh T q y
  let s : Fin 3 → Bool := Fin.cons reflected corner
  let room : Fin 3 → ℕ := Fin.cons normalRoom (fun _ => sideRoom)
  have hHeight : 0 < height := hFat.trans_le hFH
  have hOrdered (j : Fin 2) := (hT j).2.1
  have hExact := nativeCapAnnulus_exact start height mesh T E q y hOrdered hX
  have hBound (k : TerminalEscapePartition.Index) (j : Fin 2) :=
    TerminalEscapePartition.primitive_endpoints_below_hull mesh T q y hOrdered k j
  have hLower (k : TerminalEscapePartition.Index) (j : Fin 2) :=
    TerminalEscapePartition.primitive_endpoints_above_hull mesh T q y hOrdered k j
  have hHullNested := hull_nested mesh T E q y hMesh hT
    (fun j => ⟨(hQInside j).1.le, (hQInside j).2.le⟩) hyInside
  have hEFat (j : Fin 2) : (fat : ℤ) ≤ E.upper j - E.lower j := by
    have hn := hT j
    have ht := hTFat j
    have hf : (fat : ℤ) ≤ mesh := Int.ofNat_le.mpr hFM
    omega
  have hGap : ∀ j x z, x ∈ bentTrackChartLevels A O j → z ∈ bentTrackChartLevels A O j →
      x < z → (fat : ℤ) ≤ z - x := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · intro x z hx hz hxz
      have hx' := (nativeCapLevels_normal start height mesh T E q y x).mp hx
      have hz' := (nativeCapLevels_normal start height mesh T E q y z).mp hz
      rcases hx' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
        have hh : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hFH <;> omega
    · intro x z hx hz hxz
      exact nativeCapLevels_lateral_gap hMesh hFM hTGrid hQGrid hYGrid hOrdered hHullNested
        hLowerGap hUpperGap hEFat k x z hx hz hxz
  have hMarked : ∀ j x, x ∈ bentTrackChartLevels A O j →
      if s j then A.lower j < x → (room j : ℤ) ≤ x - A.lower j
      else x < A.upper j → (room j : ℤ) ≤ A.upper j - x := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · intro x hx
      have hx' := (nativeCapLevels_normal start height mesh T E q y x).mp hx
      have hh : (normalRoom : ℤ) ≤ height := Int.ofNat_le.mpr hNH
      cases reflected <;> simp only [s, room, A, tailPrismBox, Fin.cons_zero, if_true, if_false]
      all_goals rcases hx' with rfl | rfl <;> intro h <;> omega
    · intro x hx
      change if corner k then E.lower k < x → (sideRoom : ℤ) ≤ x - E.lower k
        else x < E.upper k → (sideRoom : ℤ) ≤ E.upper k - x
      simp only [A, O, bentTrackChartLevels, nativeCapObstacle, tailPrismBox, Fin.cons_succ,
        Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx
      cases hc : corner k
      · simp only [Bool.false_eq_true, if_false]
        intro hxUpper
        have hC := hCorner k
        simp only [hc, Bool.false_eq_true, if_false] at hC
        rcases hx with rfl | rfl | ⟨t, rfl | rfl⟩
        · exact hEWidth k
        · omega
        · have hb := (hBound t k).1; omega
        · have hb := (hBound t k).2; omega
      · simp only [if_true]
        intro hxLower
        have hC := hCorner k
        simp only [hc, if_true] at hC
        rcases hx with rfl | rfl | ⟨t, rfl | rfl⟩
        · omega
        · exact hEWidth k
        · have hb := (hLower t k).1; omega
        · have hb := (hLower t k).2; omega
  have hBefore (k : TerminalEscapePartition.Index) :
      if s 1 then A.lower 1 < (O k).lower 1 else (O k).upper 1 < A.upper 1 := by
    change if corner 0 then E.lower 0 < (TerminalEscapePartition.primitive mesh T q y k).lower 0
      else (TerminalEscapePartition.primitive mesh T q y k).upper 0 < E.upper 0
    have hC := hCorner 0
    have hs : (0 : ℤ) < sideRoom := Int.natCast_pos.mpr hSide
    cases hc : corner 0
    · simp only [hc, Bool.false_eq_true, if_false] at hC ⊢
      have hb := (hBound k 0).2
      omega
    · simp only [hc, if_true] at hC ⊢
      have hb := (hLower k 0).1
      omega
  have hPos (j : Fin 3) : A.lower j < A.upper j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · change start < start + (height : ℤ)
      have hh := Int.natCast_pos.mpr hHeight
      omega
    · change E.lower k < E.upper k
      have hs := Int.natCast_pos.mpr hSide
      have hw := hEWidth k
      omega
  have hConn : RegionPathConnected WireGridAdjacent
      (cohortCommonExterior A Finset.univ O : Set (Site 3)) := by
    rw [hExact]
    exact nativeCapAnnulus_connected start height mesh hHeight hMesh T E q y D R hT hTFat
      hQInside hyInside hD hR hQ hy hRoom
  obtain ⟨C, hCount, hGrid, v, hNest, hFaces, hWidths⟩ :=
    exists_wideMarkedExteriorGrid_free_axis A O s 1 fat room hFat 7
      (by simp [TerminalEscapePartition.Index]) hGap hMarked hBefore hPos hConn
  rw [← hExact]
  refine ⟨C, hCount, hGrid, v, hNest, ?_, ?_, ?_⟩
  · simpa only [s, A, tailPrismBox, Fin.cons_zero] using hFaces 0
  · exact hWidths 0
  · intro j
    exact ⟨by simpa only [s, A, tailPrismBox, Fin.cons_succ] using hFaces j.succ,
      hWidths j.succ⟩



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_nativeAnnulusChart_arbitrary_enclosure_p2mProof_c8d776b26dfa := @ContinuousRectangleTilings.exists_nativeAnnulusChart_arbitrary_enclosure_p2mProof_c8d776b26dfa
