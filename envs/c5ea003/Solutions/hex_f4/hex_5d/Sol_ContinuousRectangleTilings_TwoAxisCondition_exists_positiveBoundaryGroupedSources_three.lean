-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveBoundaryGroupedSources_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:18:03.146734+00:00
-- url     : https://prove2.me/submissions/70d08094-889b-40ba-a218-3c332011acb2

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
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_32.hex_b8.Def_RectangleTilingsBidirectionalNativeRooms
import Definitions.hex_d2.hex_fc.Def_RectangleTilingsGroupedBoundaryRoomPlacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Theorems.hex_93.hex_d1.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveCentralReceiverExterior_three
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

























private theorem modEq_min (M x y base : ℤ) (hx : Int.ModEq M x base) (hy : Int.ModEq M y base) :
    Int.ModEq M (min x y) base := by
  rcases le_total x y with h | h
  · simpa only [min_eq_left h] using hx
  · simpa only [min_eq_right h] using hy

private theorem modEq_max (M x y base : ℤ) (hx : Int.ModEq M x base) (hy : Int.ModEq M y base) :
    Int.ModEq M (max x y) base := by
  rcases le_total x y with h | h
  · simpa only [max_eq_right h] using hy
  · simpa only [max_eq_left h] using hx

theorem pieces_phase (M a : ℕ) (T : HalfOpenLatticeBox 2) (q base : Site 2) (y : ℤ)
    (ha : (M : ℤ) ∣ a)
    (hT : ∀ j, Int.ModEq (M : ℤ) (T.lower j) (base j) ∧ Int.ModEq (M : ℤ) (T.upper j) (base j))
    (hQ : ∀ j, Int.ModEq (M : ℤ) (q j) (base j)) (hy : Int.ModEq (M : ℤ) y (base 1)) :
    ∀ k j, Int.ModEq (M : ℤ) ((piece a T q y k).lower j) (base j) ∧
      Int.ModEq (M : ℤ) ((piece a T q y k).upper j) (base j) := by
  have ha0 : Int.ModEq (M : ℤ) (a : ℤ) 0 := Int.modEq_zero_iff_dvd.mpr ha
  have hyA : Int.ModEq (M : ℤ) (y + a) (base 1) := by simpa only [add_zero] using hy.add ha0
  have hQA (j : Fin 2) : Int.ModEq (M : ℤ) (q j + a) (base j) := by
    simpa only [add_zero] using (hQ j).add ha0
  intro k j
  fin_cases k <;> fin_cases j
  · exact hT 0
  · exact ⟨modEq_min _ _ _ _ (hT 1).1 hy, modEq_max _ _ _ _ (hT 1).2 hyA⟩
  · exact ⟨modEq_min _ _ _ _ (hT 0).1 (hQ 0), modEq_max _ _ _ _ (hT 0).2 (hQA 0)⟩
  · exact ⟨hy, hyA⟩
  · exact ⟨hQ 0, hQA 0⟩
  · refine ⟨modEq_min _ _ _ _ (hQ 1) hy, ?_⟩
    exact (by simpa only [add_zero] using (modEq_max _ _ _ _ (hQ 1) hy).add ha0)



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


































theorem primitive_phase (M a : ℕ) (T : HalfOpenLatticeBox 2) (q base : Site 2) (y : ℤ)
    (ha : (M : ℤ) ∣ a)
    (hT : ∀ j, Int.ModEq (M : ℤ) (T.lower j) (base j) ∧ Int.ModEq (M : ℤ) (T.upper j) (base j))
    (hQ : ∀ j, Int.ModEq (M : ℤ) (q j) (base j)) (hy : Int.ModEq (M : ℤ) y (base 1)) :
    ∀ i j, Int.ModEq (M : ℤ) ((primitive a T q y i).lower j) (base j) ∧
      Int.ModEq (M : ℤ) ((primitive a T q y i).upper j) (base j) := by
  have hPieces := pieces_phase M a T q base y ha hT hQ hy
  have ha0 : Int.ModEq (M : ℤ) (a : ℤ) 0 := Int.modEq_zero_iff_dvd.mpr ha
  have hQA (j : Fin 2) : Int.ModEq (M : ℤ) (q j + a) (base j) := by
    simpa only [add_zero] using (hQ j).add ha0
  have hyA : Int.ModEq (M : ℤ) (y + a) (base 1) := by simpa only [add_zero] using hy.add ha0
  intro i j
  cases i with
  | inl k =>
    fin_cases k <;> fin_cases j
    · exact hT 0
    · exact hT 1
    · exact hT 0
    · exact ⟨(hPieces 0 1).1, (hT 1).1⟩
    · exact hT 0
    · exact ⟨(hT 1).2, (hPieces 0 1).2⟩
  | inr i =>
    cases i with
    | inl k =>
      fin_cases k <;> fin_cases j
      · exact ⟨hQ 0, hQA 0⟩
      · exact ⟨hQ 1, hQA 1⟩
      · exact ⟨hQ 0, hQA 0⟩
      · exact ⟨(hPieces 2 1).1, hQ 1⟩
      · exact ⟨hQ 0, hQA 0⟩
      · change Int.ModEq (M : ℤ) (q 1 + a) (base 1) ∧
          Int.ModEq (M : ℤ) (max (q 1 + a) (y + a)) (base 1)
        rw [max_add_add_right]
        exact ⟨hQA 1, (hPieces 2 1).2⟩
    | inr i =>
      by_cases hb : T.upper 0 ≤ q 0
      · fin_cases j
        · simpa only [primitive, Sum.elim_inr, corridor, if_pos hb, rectangle, Matrix.cons_val_zero] using
            (show Int.ModEq (M : ℤ) (T.upper 0) (base 0) ∧ Int.ModEq (M : ℤ) (q 0) (base 0) from ⟨(hT 0).2, hQ 0⟩)
        · simpa only [primitive, Sum.elim_inr, corridor, if_pos hb, rectangle, Matrix.cons_val_one] using ⟨hy, hyA⟩
      · fin_cases j
        · simpa only [primitive, Sum.elim_inr, corridor, if_neg hb, rectangle, Matrix.cons_val_zero] using
            (show Int.ModEq (M : ℤ) (q 0 + a) (base 0) ∧ Int.ModEq (M : ℤ) (T.lower 0) (base 0) from ⟨hQA 0, (hT 0).1⟩)
        · simpa only [primitive, Sum.elim_inr, corridor, if_neg hb, rectangle, Matrix.cons_val_one] using ⟨hy, hyA⟩

theorem primitive_side_divisible (M a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (ha : (M : ℤ) ∣ a) (hT : ∀ j, (M : ℤ) ∣ T.upper j - T.lower j)
    (hQ : ∀ j, Int.ModEq (M : ℤ) (q j) (T.lower j)) (hy : Int.ModEq (M : ℤ) y (T.lower 1)) :
    ∀ i j, (M : ℤ) ∣ (primitive a T q y i).upper j - (primitive a T q y i).lower j := by
  intro i j
  have hh := primitive_phase M a T q T.lower y ha
    (fun j => ⟨Int.ModEq.refl _, (Int.modEq_iff_dvd.mpr (hT j)).symm⟩) hQ hy i j
  exact Int.modEq_iff_dvd.mp (hh.1.trans hh.2.symm)









theorem live_fat (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, (a : ℤ) ∣ T.upper j - T.lower j)
    (hQ : ∀ j, Int.ModEq (a : ℤ) (q j) (T.lower j)) (hy : Int.ModEq (a : ℤ) y (T.lower 1)) :
    ∀ i ∈ live a T q y, ∀ j, (a : ℤ) ≤ (primitive a T q y i).upper j - (primitive a T q y i).lower j := by
  intro i hi j
  apply Int.le_of_dvd ?_ (primitive_side_divisible a a T q y (dvd_refl _) hT hQ hy i j)
  have hh := (mem_live _ _ _ _ _).mp hi j
  omega

end ContinuousRectangleTilings.TerminalEscapePartition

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

/-! A fixed source square can escape to either lateral side. In either
direction the complete native region is its literal rectangular hull. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition











theorem bidirectionalNative_hull (mesh : ℕ) (p : Site 2) (backwards : Bool) :
    hull mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1) =
      bidirectionalNativeBase mesh p backwards := by
  have hm : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
  apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j <;> cases backwards <;>
    simp [hull, square, bidirectionalNativeTarget, bidirectionalNativeBase,
      nativeBranchLower, nativeBranchUpper] <;> omega

theorem bidirectionalNative_cells (mesh : ℕ) (p : Site 2) (backwards : Bool) :
    cells mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1) =
      (bidirectionalNativeBase mesh p backwards).finsetCells := by
  have hb : bridge mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1) =
      bidirectionalNativeBase mesh p backwards := by
    have hm : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
    apply HalfOpenLatticeBox.ext <;> funext j <;> fin_cases j <;> cases backwards <;>
      simp [bridge, square, bidirectionalNativeTarget, bidirectionalNativeBase,
        nativeBranchLower, nativeBranchUpper] <;> omega
  apply Finset.Subset.antisymm
  · simpa only [bidirectionalNative_hull] using
      hull_contains mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1)
  · intro u hu
    exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by
      change u ∈ (bridge mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1)).finsetCells
      rw [hb]
      exact hu⟩

theorem bidirectionalNative_liveFat (mesh : ℕ) (p : Site 2) (backwards : Bool) :
    ∀ v ∈ live mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1), ∀ j,
      (mesh : ℤ) ≤ (primitive mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1) v).upper j -
        (primitive mesh (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1) v).lower j := by
  apply live_fat
  · intro j
    change (mesh : ℤ) ∣ p j + (mesh : ℤ) - p j
    simpa only [add_sub_cancel_left] using dvd_refl (mesh : ℤ)
  · intro j
    apply Int.modEq_iff_dvd.mpr
    fin_cases j
    · cases backwards
      · change (mesh : ℤ) ∣ p 0 - (p 0 + 2 * (mesh : ℤ))
        convert dvd_mul_left (mesh : ℤ) (-2) using 1 <;> ring
      · change (mesh : ℤ) ∣ p 0 - (p 0 - 2 * (mesh : ℤ))
        convert dvd_mul_left (mesh : ℤ) 2 using 1 <;> ring
    · change (mesh : ℤ) ∣ p 1 - p 1
      exact ⟨0, by ring⟩
  · exact Int.ModEq.refl _

theorem TwoAxisCondition.exists_bidirectionalGroupedNativeOutlets_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldCount oldBound : ℕ, ∃ K fat oldClear : ℕ, 0 < fat ∧ 0 < oldClear ∧
    ∀ (packetGap packetHeight : ℕ) (mesh : ℕ+),
    oldClear ≤ packetGap → a * M + packetGap ≤ packetHeight → fat ≤ mesh →
    2 * (a * M + packetGap) + 2 * packetGap + K * (a * M + M + packetGap) ≤ mesh →
    ∀ (p : Site 2) (backwards : Bool) (start : ℤ) (height oldN : ℕ) (old : Fin oldN → HalfOpenLatticeBox 3),
    (mesh : ℕ) ≤ height → oldN ≤ oldCount →
    (∀ j, (old j).IsNestedIn (tailPrismBox start height (square mesh p))) →
    (∀ j k, (minimum : ℤ) ≤ (old j).upper k - (old j).lower k ∧
      (old j).upper k - (old j).lower k ≤ (oldBound : ℤ)) →
    (∀ j, (old j).lower 0 = start ∨ (oldClear : ℤ) ≤ (old j).lower 0 - start) →
    (∀ j, (old j).upper 0 = start + (height : ℤ) ∨ (oldClear : ℤ) ≤ start + (height : ℤ) - (old j).upper 0) →
    (∀ j k, (oldClear : ℤ) ≤ (old j).lower k.succ - p k ∧
      (oldClear : ℤ) ≤ p k + (mesh : ℤ) - (old j).upper k.succ) →
    Pairwise (fun j k => (old j).SeparatedBy (old k) (oldClear : ℤ)) →
    ∀ reflected : Bool,
    ∃ X : ExteriorReceiver P M a K packetGap (bidirectionalNativeRoom mesh p backwards start height),
      X.source = tailPrismBox start height (square mesh (bidirectionalNativeTarget mesh p backwards)) ∧
      X.axis = 0 ∧ X.reflected = reflected ∧ X.height = packetHeight ∧
      (∀ j : Fin 2, bidirectionalNativeTarget mesh p backwards j ≤ X.frame.frame.box.lower j.succ ∧
        X.frame.frame.box.upper j.succ ≤ bidirectionalNativeTarget mesh p backwards j + (mesh : ℤ)) ∧
      FiniteRegionTiling P (((bidirectionalNativeRoom mesh p backwards start height).finsetCells \
        Finset.univ.biUnion (fun j => (old j).finsetCells)) ∪ X.output) ∧
      finiteRegionCharge P X.output = -finiteRegionCharge P
        ((bidirectionalNativeRoom mesh p backwards start height).finsetCells \ Finset.univ.biUnion (fun j => (old j).finsetCells)) := by
  obtain ⟨D, hD, init⟩ := hP.exists_oneSidedNativeOutlets_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, init⟩ := init M hM hDM
  refine ⟨minimum, hMin, fun a ha haM oldCount oldBound => ?_⟩
  obtain ⟨K, fat, oldClear, hFat, hOldClear, init⟩ := init a ha haM oldCount oldBound
  refine ⟨K, fat, oldClear, hFat, hOldClear, ?_⟩
  intro packetGap packetHeight mesh hGap hHeight hFatMesh hWidth p backwards start height oldN old hSourceHeight
    hCount hNest hOldWidth hLower hUpper hLateral hSep reflected
  have hBranch : (square (mesh : ℕ) p).upper 0 + (mesh : ℤ) ≤ bidirectionalNativeTarget mesh p backwards 0 ∨
      bidirectionalNativeTarget mesh p backwards 0 + (mesh : ℤ) + mesh ≤ (square (mesh : ℕ) p).lower 0 := by
    cases backwards <;> simp [square, bidirectionalNativeTarget] <;> omega
  have h := init packetGap packetHeight mesh hGap hHeight hFatMesh hWidth
    (square mesh p) (bidirectionalNativeTarget mesh p backwards) (p 1) start height hSourceHeight
    (fun j => by change (mesh : ℤ) ≤ p j + (mesh : ℤ) - p j; omega)
    hBranch (bidirectionalNative_liveFat mesh p backwards) oldN old hCount hNest hOldWidth hLower hUpper hLateral hSep reflected
  rw [bidirectionalNative_hull] at h
  simpa only [bidirectionalNative_cells, tailPrismCells_box, bidirectionalNativeRoom] using h

end ContinuousRectangleTilings

end

/-! Actual source frames determine the native rooms. Sources at the two
movie faces remain fixed. A long phase supplies their normal room; late
guards are imposed only between entire original source frames. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours ProjectedRodExterior
open scoped Classical



theorem boundarySourceCoordinate_spec (C mesh bound : ℕ) (lo hi f u : ℤ)
    (hInside : lo ≤ f ∧ f ≤ u ∧ u ≤ hi) (hWidth : u - f ≤ (bound : ℤ))
    (hMesh : bound + 8 * C ≤ mesh) (hAmbient : ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ hi - lo) :
    let p := boundarySourceCoordinate C mesh lo hi f
    lo ≤ p ∧ p + (mesh : ℤ) ≤ hi ∧ p ≤ f ∧ u ≤ p + (mesh : ℤ) ∧
      (p = lo ∨ 4 * (C : ℤ) ≤ p - lo) ∧
      (p + (mesh : ℤ) = hi ∨ 4 * (C : ℤ) ≤ hi - (p + (mesh : ℤ))) := by
  have hm := Int.ofNat_le.mpr hMesh
  push_cast at hm hAmbient
  dsimp only [boundarySourceCoordinate]
  split_ifs <;> omega



theorem boundaryNativeInterval_spec (C mesh : ℕ) (lo hi f u p : ℤ)
    (hAmbient : ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ hi - lo)
    (hSource : lo ≤ p ∧ p + (mesh : ℤ) ≤ hi ∧ p ≤ f ∧ u ≤ p + (mesh : ℤ) ∧
      (p = lo ∨ 4 * (C : ℤ) ≤ p - lo) ∧
      (p + (mesh : ℤ) = hi ∨ 4 * (C : ℤ) ≤ hi - (p + (mesh : ℤ))))
    (hFU : f ≤ u) :
    let b := boundaryNativeBackwards C mesh lo p
    let l := nativeBranchLower mesh p b
    let r := nativeBranchUpper mesh p b
    lo ≤ l ∧ r ≤ hi ∧ l ≤ p ∧ p + (mesh : ℤ) ≤ r ∧ r - l = 3 * (mesh : ℤ) ∧
      (l = lo ∨ 4 * (C : ℤ) ≤ l - lo) ∧
      (r = hi ∨ 4 * (C : ℤ) ≤ hi - r) ∧
      f - 3 * (mesh : ℤ) ≤ l ∧ r ≤ u + 3 * (mesh : ℤ) := by
  push_cast at hAmbient
  dsimp only [boundaryNativeBackwards, nativeBranchLower, nativeBranchUpper]
  by_cases h : lo + 2 * (mesh : ℤ) + 4 * (C : ℤ) ≤ p
  · simp only [h, decide_true, if_true]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    omega





theorem exists_boundaryNativeRoomGeometry (C mesh bound : ℕ) (hMeshPos : 0 < mesh)
    (B : HalfOpenLatticeBox 3) (F : HalfOpenLatticeBox 2) (upper : Bool)
    (hFrame : F.IsNestedIn (tailLatticeBox B))
    (hWidth : ∀ j, F.upper j - F.lower j ≤ (bound : ℤ))
    (hMesh : bound + 8 * C ≤ mesh)
    (hLateral : ∀ j : Fin 2, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ)
    (hMovie : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0) :
    ∃ p : Site 2, ∃ backwards : Bool, BoundaryNativeRoomGeometry C mesh B F upper p backwards := by
  let p : Site 2 := fun j => boundarySourceCoordinate C mesh (B.lower j.succ) (B.upper j.succ) (F.lower j)
  let backwards := boundaryNativeBackwards C mesh (B.lower 1) (p 0)
  have hS (j : Fin 2) :
      B.lower j.succ ≤ p j ∧ p j + (mesh : ℤ) ≤ B.upper j.succ ∧ p j ≤ F.lower j ∧ F.upper j ≤ p j + (mesh : ℤ) ∧
      (p j = B.lower j.succ ∨ 4 * (C : ℤ) ≤ p j - B.lower j.succ) ∧
      (p j + (mesh : ℤ) = B.upper j.succ ∨ 4 * (C : ℤ) ≤ B.upper j.succ - (p j + (mesh : ℤ))) :=
    boundarySourceCoordinate_spec C mesh bound
      (B.lower j.succ) (B.upper j.succ) (F.lower j) (F.upper j) (hFrame j) (hWidth j) hMesh (hLateral j)
  have hN : B.lower 1 ≤ nativeBranchLower mesh (p 0) backwards ∧
      nativeBranchUpper mesh (p 0) backwards ≤ B.upper 1 ∧
      nativeBranchLower mesh (p 0) backwards ≤ p 0 ∧ p 0 + (mesh : ℤ) ≤ nativeBranchUpper mesh (p 0) backwards ∧
      nativeBranchUpper mesh (p 0) backwards - nativeBranchLower mesh (p 0) backwards = 3 * (mesh : ℤ) ∧
      (nativeBranchLower mesh (p 0) backwards = B.lower 1 ∨ 4 * (C : ℤ) ≤ nativeBranchLower mesh (p 0) backwards - B.lower 1) ∧
      (nativeBranchUpper mesh (p 0) backwards = B.upper 1 ∨ 4 * (C : ℤ) ≤ B.upper 1 - nativeBranchUpper mesh (p 0) backwards) ∧
      F.lower 0 - 3 * (mesh : ℤ) ≤ nativeBranchLower mesh (p 0) backwards ∧
      nativeBranchUpper mesh (p 0) backwards ≤ F.upper 0 + 3 * (mesh : ℤ) :=
    boundaryNativeInterval_spec C mesh (B.lower 1) (B.upper 1) (F.lower 0) (F.upper 0) (p 0)
      (hLateral 0) (hS 0) (hFrame 0).2.1
  have hMp : (0 : ℤ) < mesh := Int.natCast_pos.mpr hMeshPos
  push_cast at hMovie
  refine ⟨p, backwards, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hS j).2.2.1, (hFrame j).2.1, (hS j).2.2.2.1⟩
  · intro j
    fin_cases j
    · cases upper <;> simp [bidirectionalNativeRoom, tailPrismBox, boundaryNativeStart] <;> omega
    · change B.lower 1 ≤ nativeBranchLower mesh (p 0) backwards ∧
        nativeBranchLower mesh (p 0) backwards ≤ nativeBranchUpper mesh (p 0) backwards ∧
        nativeBranchUpper mesh (p 0) backwards ≤ B.upper 1
      exact ⟨hN.1, by have h := hN.2.2.2.2.1; omega, hN.2.1⟩
    · change B.lower 2 ≤ p 1 ∧ p 1 ≤ p 1 + (mesh : ℤ) ∧ p 1 + (mesh : ℤ) ≤ B.upper 2
      exact ⟨(hS 1).1, by omega, (hS 1).2.1⟩
  · intro j
    fin_cases j
    · cases upper <;> simp [bidirectionalNativeRoom, tailPrismBox, boundaryNativeStart] <;> omega
    · exact hN.2.2.2.2.2.1
    · exact (hS 1).2.2.2.2.1
  · intro j
    fin_cases j
    · cases upper <;> simp [bidirectionalNativeRoom, tailPrismBox, boundaryNativeStart] <;> omega
    · exact hN.2.2.2.2.2.2.1
    · exact (hS 1).2.2.2.2.2
  · intro j
    fin_cases j <;> cases backwards <;>
      simp [bidirectionalNativeRoom, bidirectionalNativeBase, tailPrismBox, nativeBranchLower, nativeBranchUpper] <;> ring
  · intro j
    fin_cases j
    · exact hN.2.2.2.2.2.2.2
    · have h := hS 1
      have hFu := (hFrame 1).2.1
      change F.lower 1 - 3 * (mesh : ℤ) ≤ p 1 ∧ p 1 + (mesh : ℤ) ≤ F.upper 1 + 3 * (mesh : ℤ)
      omega
  · cases upper <;> simp [boundaryNativeStart] <;> omega

namespace BoundaryNativeRoomGeometry

variable {C mesh : ℕ} {B : HalfOpenLatticeBox 3} {F : HalfOpenLatticeBox 2}
  {upper : Bool} {p : Site 2} {backwards : Bool}

theorem nonspanning (G : BoundaryNativeRoomGeometry C mesh B F upper p backwards)
    (hMeshPos : 0 < mesh)
    (hLateral : ∀ j : Fin 2, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ) :
    NonspanningTwo B (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh) := by
  let R := bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh
  have hProper (j : Fin 2) : B.lower j.succ < R.lower j.succ ∨ R.upper j.succ < B.upper j.succ := by
    have hn := G.inside j.succ
    have hw := G.widths j.succ
    have ha := hLateral j
    have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr hMeshPos
    by_cases h : B.lower j.succ < R.lower j.succ
    · exact Or.inl h
    · right
      change R.upper j.succ - R.lower j.succ = _ at hw
      change B.lower j.succ ≤ R.lower j.succ ∧ R.lower j.succ ≤ R.upper j.succ ∧ R.upper j.succ ≤ B.upper j.succ at hn
      push_cast at ha
      split_ifs at hw <;> omega
  exact ⟨1, 2, by decide, hProper 0, hProper 1⟩

theorem separated_of_lateral_guard (G : BoundaryNativeRoomGeometry C mesh B F upper p backwards)
    {A : HalfOpenLatticeBox 3} {gap : ℤ}
    (h : F.SeparatedBy (tailLatticeBox A) (3 * (mesh : ℤ) + gap)) :
    (bidirectionalNativeRoom mesh p backwards (boundaryNativeStart B mesh upper) mesh).SeparatedBy A gap := by
  obtain ⟨j, hj | hj⟩ := h
  · have he := G.expansion j
    exact ⟨j.succ, Or.inl (by change F.upper j + (3 * (mesh : ℤ) + gap) ≤ A.lower j.succ at hj; omega)⟩
  · have he := G.expansion j
    exact ⟨j.succ, Or.inr (by change A.upper j.succ + (3 * (mesh : ℤ) + gap) ≤ F.lower j at hj; omega)⟩

theorem old_input_data (G : BoundaryNativeRoomGeometry C mesh B F upper p backwards)
    {n oldBound oldClear : ℕ} (old : Fin n → HalfOpenLatticeBox 3)
    (hOldNest : ∀ j, (old j).IsNestedIn B)
    (hFace : ∀ j, if upper then (old j).upper 0 = B.upper 0 else (old j).lower 0 = B.lower 0)
    (hWidth : ∀ j, (old j).upper 0 - (old j).lower 0 ≤ (oldBound : ℤ))
    (hLateral : ∀ j k, (oldClear : ℤ) ≤ (old j).lower k.succ - F.lower k ∧
      (oldClear : ℤ) ≤ F.upper k - (old j).upper k.succ)
    (hMesh : oldBound + oldClear ≤ mesh) :
    let start := boundaryNativeStart B mesh upper
    (∀ j, (old j).IsNestedIn (tailPrismBox start mesh (square mesh p))) ∧
    (∀ j, (old j).lower 0 = start ∨ (oldClear : ℤ) ≤ (old j).lower 0 - start) ∧
    (∀ j, (old j).upper 0 = start + (mesh : ℤ) ∨ (oldClear : ℤ) ≤ start + (mesh : ℤ) - (old j).upper 0) ∧
    (∀ j k, (oldClear : ℤ) ≤ (old j).lower k.succ - p k ∧
      (oldClear : ℤ) ≤ p k + (mesh : ℤ) - (old j).upper k.succ) := by
  intro start
  have hm := Int.ofNat_le.mpr hMesh
  push_cast at hm
  have hNorm (j : Fin n) :
      start ≤ (old j).lower 0 ∧ (old j).upper 0 ≤ start + (mesh : ℤ) ∧
      ((old j).lower 0 = start ∨ (oldClear : ℤ) ≤ (old j).lower 0 - start) ∧
      ((old j).upper 0 = start + (mesh : ℤ) ∨ (oldClear : ℤ) ≤ start + (mesh : ℤ) - (old j).upper 0) := by
    have hn := hOldNest j 0
    have hf := hFace j
    have hw := hWidth j
    cases upper <;> simp [start, boundaryNativeStart] at hf ⊢ <;> omega
  have hLat (j : Fin n) (k : Fin 2) : (oldClear : ℤ) ≤ (old j).lower k.succ - p k ∧
      (oldClear : ℤ) ≤ p k + (mesh : ℤ) - (old j).upper k.succ := by
    have hf := G.frame_inside k
    have hl := hLateral j k
    change p k ≤ F.lower k ∧ F.lower k ≤ F.upper k ∧ F.upper k ≤ p k + (mesh : ℤ) at hf
    omega
  refine ⟨?_, fun j => (hNorm j).2.2.1, fun j => (hNorm j).2.2.2, hLat⟩
  intro j k
  refine Fin.cases ?_ (fun k => ?_) k
  · change start ≤ (old j).lower 0 ∧ (old j).lower 0 ≤ (old j).upper 0 ∧ (old j).upper 0 ≤ start + (mesh : ℤ)
    exact ⟨(hNorm j).1, (hOldNest j 0).2.1, (hNorm j).2.1⟩
  · have hn := (hOldNest j k.succ).2.1
    have hl := hLat j k
    change p k ≤ (old j).lower k.succ ∧ (old j).lower k.succ ≤ (old j).upper k.succ ∧ (old j).upper k.succ ≤ p k + (mesh : ℤ)
    omega

end BoundaryNativeRoomGeometry

theorem boundaryNativeRooms_separated {C mesh : ℕ} {B : HalfOpenLatticeBox 3}
    {F H : HalfOpenLatticeBox 2} {up uq : Bool} {p q : Site 2} {bp bq : Bool}
    (G : BoundaryNativeRoomGeometry C mesh B F up p bp)
    (Hroom : BoundaryNativeRoomGeometry C mesh B H uq q bq) (gap : ℤ)
    (hTime : 2 * (mesh : ℤ) + gap ≤ B.upper 0 - B.lower 0)
    (hFrame : up = uq → F.SeparatedBy H (6 * (mesh : ℤ) + gap)) :
    (bidirectionalNativeRoom mesh p bp (boundaryNativeStart B mesh up) mesh).SeparatedBy
      (bidirectionalNativeRoom mesh q bq (boundaryNativeStart B mesh uq) mesh) gap := by
  by_cases h : up = uq
  · obtain ⟨j, hj | hj⟩ := hFrame h
    · have hp := G.expansion j
      have hq := Hroom.expansion j
      exact ⟨j.succ, Or.inl (by omega)⟩
    · have hp := G.expansion j
      have hq := Hroom.expansion j
      exact ⟨j.succ, Or.inr (by omega)⟩
  · refine ⟨0, ?_⟩
    cases up <;> cases uq <;> simp_all [bidirectionalNativeRoom, tailPrismBox, boundaryNativeStart] <;> omega

theorem exists_simultaneous_boundaryNativeRooms {ι : Type} (C mesh bound : ℕ) (hMeshPos : 0 < mesh)
    (B : HalfOpenLatticeBox 3) (F : ι → HalfOpenLatticeBox 2) (upper : ι → Bool)
    (hFrame : ∀ r, (F r).IsNestedIn (tailLatticeBox B))
    (hWidth : ∀ r j, (F r).upper j - (F r).lower j ≤ (bound : ℤ))
    (hMesh : bound + 8 * C ≤ mesh)
    (hLateral : ∀ j : Fin 2, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ)
    (hMovie : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0)
    (hGuard : Pairwise fun r s => upper r = upper s → (F r).SeparatedBy (F s) (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1)) :
    ∃ (p : ι → Site 2) (backwards : ι → Bool),
      (∀ r, BoundaryNativeRoomGeometry C mesh B (F r) (upper r) (p r) (backwards r)) ∧
      (Pairwise fun r s =>
        (bidirectionalNativeRoom mesh (p r) (backwards r) (boundaryNativeStart B mesh (upper r)) mesh).SeparatedBy
          (bidirectionalNativeRoom mesh (p s) (backwards s) (boundaryNativeStart B mesh (upper s)) mesh) (6 * (C : ℤ) + 1)) ∧
      (∀ r, NonspanningTwo B
        (bidirectionalNativeRoom mesh (p r) (backwards r) (boundaryNativeStart B mesh (upper r)) mesh)) := by
  choose p backwards hG using fun r => exists_boundaryNativeRoomGeometry C mesh bound hMeshPos B (F r) (upper r)
    (hFrame r) (hWidth r) hMesh hLateral hMovie
  refine ⟨p, backwards, hG, ?_, fun r => (hG r).nonspanning hMeshPos hLateral⟩
  intro r s hrs
  apply boundaryNativeRooms_separated (hG r) (hG s) (6 * (C : ℤ) + 1)
  · push_cast at hMovie
    omega
  · simpa only [add_assoc] using hGuard hrs

end ContinuousRectangleTilings

end

/-! Fixed input fragments are grouped by their original packet. Their local
clearance is chosen before the number of packet rooms. Only the literal
rectangular rooms and continuing foreign carriers need late clearance. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours ProjectedRodExterior
open scoped Classical

theorem FiniteRegionTiling.close_groupedReceiverExterior
    {d : ℕ} {P : Finset (Box d)} {ι : Type}
    (B W : Finset (Site d)) (I J : Finset ι) (R : ι → Finset (Site d))
    (old output : ↥J → Finset (Site d))
    (hJI : J ⊆ I) (hNest : ∀ r ∈ I, R r ⊆ B)
    (hPair : (I : Set ι).PairwiseDisjoint R)
    (hAvoid : ∀ r ∈ I, Disjoint (R r) W)
    (hOld : ∀ r, old r ⊆ R r)
    (hNative : ∀ r : ↥J, FiniteRegionTiling P ((R r \ old r) ∪ output r))
    (hOutput : (Finset.univ.biUnion output) ⊆ B \ (W ∪ I.biUnion R))
    (hOutputPair : Pairwise fun r s => Disjoint (output r) (output s))
    (hBulk : finiteRegionCharge P ((B \ (W ∪ I.biUnion R)) \ Finset.univ.biUnion output) = 0 →
      FiniteRegionTiling P ((B \ (W ∪ I.biUnion R)) \ Finset.univ.biUnion output))
    (hWhole : finiteRegionCharge P (B \ ((W ∪ (I \ J).biUnion R) ∪ Finset.univ.biUnion old)) = 0) :
    FiniteRegionTiling P (B \ ((W ∪ (I \ J).biUnion R) ∪ Finset.univ.biUnion old)) := by
  classical
  let reserved := W ∪ (I \ J).biUnion R
  have hSplit : reserved ∪ (Finset.univ : Finset ↥J).biUnion (fun r => R r) = W ∪ I.biUnion R := by
    ext u
    simp only [reserved, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_sdiff, true_and]
    constructor
    · rintro ((h | ⟨r, ⟨hr, _⟩, hu⟩) | ⟨r, hu⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r, hr, hu⟩
      · exact Or.inr ⟨r.val, hJI r.property, hu⟩
    · rintro (h | ⟨r, hr, hu⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hj : r ∈ J
        · exact Or.inr ⟨⟨r, hj⟩, hu⟩
        · exact Or.inl (Or.inr ⟨r, ⟨hr, hj⟩, hu⟩)
  apply FiniteRegionTiling.close_nativePacketBulk (Finset.univ : Finset ↥J) B reserved
    (fun r => R r) old output ?_ (fun r _ => hOld r) ?_ ?_ ?_
    (fun r _ => hNative r) ?_ hWhole
  · intro r _ u hu
    refine Finset.mem_sdiff.mpr ⟨hNest r (hJI r.property) hu, ?_⟩
    intro hx
    rcases Finset.mem_union.mp hx with hw | ht
    · exact Finset.disjoint_left.mp (hAvoid r (hJI r.property)) hu hw
    · obtain ⟨s, hs, hsU⟩ := Finset.mem_biUnion.mp ht
      exact Finset.disjoint_left.mp (hPair (hJI r.property) (Finset.mem_sdiff.mp hs).1
        (fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ r.property))) hu hsU
  · intro r _ s _ hrs
    exact hPair (hJI r.property) (hJI s.property) (fun h => hrs (Subtype.ext h))
  · intro r _ u hu
    rw [hSplit]
    exact hOutput (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hu⟩)
  · intro r _ s _ hrs
    exact hOutputPair hrs
  · simpa only [hSplit] using hBulk



end ContinuousRectangleTilings

end

/-! The actual grouped input configuration at the two movie faces is
positively filled. Native room placement, local fillers, outgoing packets
and the common positive bulk are all constructed, preserving every input. -/

set_option autoImplicit false
set_option maxHeartbeats 11500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours ProjectedRodExterior
open scoped Classical

theorem TwoAxisCondition.exists_positiveBoundaryGroupedSources_three_p2mProof_d6ac4c795f34
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldCount oldBound : ℕ, ∃ K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
    ∀ nativeCount carrierCount : ℕ, ∃ fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
    ∀ (packetGap packetHeight C frameBound : ℕ) (mesh : ℕ+),
    oldClear ≤ packetGap → clear ≤ packetGap → a * M + packetGap ≤ packetHeight →
    packetHeight ≤ C → 27 * fat < C → oldFat ≤ mesh →
    2 * (a * M + packetGap) + 2 * packetGap + K * (a * M + M + packetGap) ≤ mesh →
    oldBound + oldClear ≤ mesh → frameBound + 8 * C ≤ mesh →
    ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
      (I J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
      (F : ↥J → HalfOpenLatticeBox 2) (upper : ↥J → Bool)
      (oldN : ↥J → ℕ) (old : ∀ r, Fin (oldN r) → HalfOpenLatticeBox 3),
    J ⊆ I → Fintype.card V ≤ nativeCount → I.card ≤ carrierCount →
    (∀ j : Fin 2, ((5 * (mesh : ℕ) + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ) →
    ((2 * (mesh : ℕ) + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0 →
    (∀ v, HasRegularEndpoints B C (W v)) →
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))) →
    (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty →
    (∀ r ∈ I \ J, (foreign r).IsNestedIn B) →
    (∀ r ∈ I \ J, ∀ j, (C : ℤ) ≤ (foreign r).upper j - (foreign r).lower j) →
    (∀ r ∈ I \ J, NonspanningTwo B (foreign r)) →
    (∀ r ∈ I \ J, ∀ j, (foreign r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (foreign r).lower j - B.lower j) →
    (∀ r ∈ I \ J, ∀ j, (foreign r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (foreign r).upper j) →
    (((I \ J : Finset ι) : Set ι).Pairwise fun r t => (foreign r).SeparatedBy (foreign t) (6 * (C : ℤ) + 1)) →
    (∀ r ∈ I \ J, ∀ v, (foreign r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) →
    (∀ r, (F r).IsNestedIn (tailLatticeBox B)) →
    (∀ r j, (F r).upper j - (F r).lower j ≤ (frameBound : ℤ)) →
    (Pairwise fun r s => upper r = upper s → (F r).SeparatedBy (F s) (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1)) →
    (∀ s r, r ∈ I \ J → (F s).SeparatedBy (tailLatticeBox (foreign r)) (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1)) →
    (∀ s v, (F s).SeparatedBy (tailLatticeBox (W v)) (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1)) →
    (∀ r, oldN r ≤ oldCount) →
    (∀ r j, (old r j).IsNestedIn B) →
    (∀ r j, if upper r then (old r j).upper 0 = B.upper 0 else (old r j).lower 0 = B.lower 0) →
    (∀ r j k, (minimum : ℤ) ≤ (old r j).upper k - (old r j).lower k ∧
      (old r j).upper k - (old r j).lower k ≤ (oldBound : ℤ)) →
    (∀ r j k, (oldClear : ℤ) ≤ (old r j).lower k.succ - (F r).lower k ∧
      (oldClear : ℤ) ≤ (F r).upper k - (old r j).upper k.succ) →
    (∀ r, Pairwise fun j k => (old r j).SeparatedBy (old r k) (oldClear : ℤ)) →
    let reserved := (Finset.univ.biUnion fun v => (W v).finsetCells) ∪ (I \ J).biUnion fun r => (foreign r).finsetCells
    let holes := Finset.univ.biUnion fun r => Finset.univ.biUnion fun j => (old r j).finsetCells
    finiteRegionCharge P (B.finsetCells \ (reserved ∪ holes)) = 0 →
    FiniteRegionTiling P (B.finsetCells \ (reserved ∪ holes)) := by
  classical
  obtain ⟨Dn, hDn, nativeInit⟩ := hP.exists_bidirectionalGroupedNativeOutlets_three
  obtain ⟨Db, hDb, bulkInit⟩ := hP.exists_positiveCentralReceiverExterior_three
  refine ⟨Dn + Db + 1, by omega, fun M hM hDM => ?_⟩
  obtain ⟨mn, hmn, nativeInit⟩ := nativeInit M hM (by omega)
  obtain ⟨mb, hmb, bulkInit⟩ := bulkInit M hM (by omega)
  let minimum := mn + mb + 1
  refine ⟨minimum, by dsimp [minimum]; omega, fun a ha haM oldCount oldBound => ?_⟩
  have han : mn ≤ a := by dsimp [minimum] at ha; omega
  have hab : mb ≤ a := by dsimp [minimum] at ha; omega
  obtain ⟨K, oldFat, oldClear, hOldFat, hOldClear, nativeInit⟩ := nativeInit a han haM oldCount oldBound
  refine ⟨K, oldFat, oldClear, hOldFat, hOldClear, fun nativeCount carrierCount => ?_⟩
  obtain ⟨fat, clear, hFat, hClear, bulkInit⟩ := bulkInit a K nativeCount carrierCount hab
  refine ⟨fat, clear, hFat, hClear, ?_⟩
  intro packetGap packetHeight C frameBound mesh hOldGap hGap hPacketHeight hPacketC hCoarse hOldMesh hSpan hOldFits hFrameFits
    V ι inst B W I J foreign F upper oldN old hJI hNV hNR hLateral hMovie hRegular hConnected hNE
    hForeignNest hForeignInner hForeignNS hForeignLower hForeignUpper hForeignPair hForeignAvoid
    hFrameNest hFrameWidth hFramePair hFrameForeign hFrameW hCount hOldNest hOldFace hOldWidth hOldLateral hOldSep
    reserved holes hWhole
  obtain ⟨p, backwards, G, hNativePair, hNativeNS⟩ :=
    exists_simultaneous_boundaryNativeRooms C mesh frameBound mesh.pos B F upper hFrameNest hFrameWidth hFrameFits
      hLateral hMovie hFramePair
  let node (r : ↥J) := bidirectionalNativeRoom mesh (p r) (backwards r) (boundaryNativeStart B mesh (upper r)) mesh
  let R (r : ι) := if hr : r ∈ J then node ⟨r, hr⟩ else foreign r
  have hSource (r : ↥J) : R r = node r := by simp [R]
  have hForeign (r : ι) (hr : r ∉ J) : R r = foreign r := by simp [R, hr]
  have hCMesh : C ≤ (mesh : ℕ) := by omega
  have hCz := Int.ofNat_le.mpr hCMesh
  have hNodeInner (r : ↥J) (j : Fin 3) : (C : ℤ) ≤ (node r).upper j - (node r).lower j := by
    have hw := (G r).widths j
    change (node r).upper j - (node r).lower j = _ at hw
    split_ifs at hw <;> omega
  have hRInside (r : ι) (hr : r ∈ I) : (R r).IsNestedIn B := by
    by_cases hj : r ∈ J
    · rw [hSource ⟨r, hj⟩]
      exact (G ⟨r, hj⟩).inside
    · rw [hForeign r hj]
      exact hForeignNest r (Finset.mem_sdiff.mpr ⟨hr, hj⟩)
  have hRInner (r : ι) (hr : r ∈ I) (j : Fin 3) : (C : ℤ) ≤ (R r).upper j - (R r).lower j := by
    by_cases hj : r ∈ J
    · rw [hSource ⟨r, hj⟩]
      exact hNodeInner ⟨r, hj⟩ j
    · rw [hForeign r hj]
      exact hForeignInner r (Finset.mem_sdiff.mpr ⟨hr, hj⟩) j
  have hRNS (r : ι) (hr : r ∈ I) : NonspanningTwo B (R r) := by
    by_cases hj : r ∈ J
    · rw [hSource ⟨r, hj⟩]
      exact hNativeNS ⟨r, hj⟩
    · rw [hForeign r hj]
      exact hForeignNS r (Finset.mem_sdiff.mpr ⟨hr, hj⟩)
  have hRLower (r : ι) (hr : r ∈ I) (j : Fin 3) : (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j := by
    by_cases hj : r ∈ J
    · rw [hSource ⟨r, hj⟩]
      exact (G ⟨r, hj⟩).lower_clear j
    · rw [hForeign r hj]
      exact hForeignLower r (Finset.mem_sdiff.mpr ⟨hr, hj⟩) j
  have hRUpper (r : ι) (hr : r ∈ I) (j : Fin 3) : (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j := by
    by_cases hj : r ∈ J
    · rw [hSource ⟨r, hj⟩]
      exact (G ⟨r, hj⟩).upper_clear j
    · rw [hForeign r hj]
      exact hForeignUpper r (Finset.mem_sdiff.mpr ⟨hr, hj⟩) j
  have hRPair : (I : Set ι).Pairwise fun r s => (R r).SeparatedBy (R s) (6 * (C : ℤ) + 1) := by
    intro r hr s hs hrs
    by_cases hj : r ∈ J <;> by_cases hk : s ∈ J
    · rw [hSource ⟨r, hj⟩, hSource ⟨s, hk⟩]
      exact hNativePair (fun h => hrs (congrArg Subtype.val h))
    · rw [hSource ⟨r, hj⟩, hForeign s hk]
      exact (G ⟨r, hj⟩).separated_of_lateral_guard (by
        simpa only [add_assoc] using hFrameForeign ⟨r, hj⟩ s (Finset.mem_sdiff.mpr ⟨hs, hk⟩))
    · rw [hForeign r hj, hSource ⟨s, hk⟩]
      exact ((G ⟨s, hk⟩).separated_of_lateral_guard (by
        simpa only [add_assoc] using hFrameForeign ⟨s, hk⟩ r (Finset.mem_sdiff.mpr ⟨hr, hj⟩))).symm
    · rw [hForeign r hj, hForeign s hk]
      exact hForeignPair (Finset.mem_sdiff.mpr ⟨hr, hj⟩) (Finset.mem_sdiff.mpr ⟨hs, hk⟩) hrs
  have hRAvoid (r : ι) (hr : r ∈ I) (v : V) : (R r).SeparatedBy (W v) (3 * (C : ℤ) + 1) := by
    by_cases hj : r ∈ J
    · rw [hSource ⟨r, hj⟩]
      exact (G ⟨r, hj⟩).separated_of_lateral_guard (by simpa only [add_assoc] using hFrameW ⟨r, hj⟩ v)
    · rw [hForeign r hj]
      exact hForeignAvoid r (Finset.mem_sdiff.mpr ⟨hr, hj⟩) v
  have hOldData (r : ↥J) := (G r).old_input_data (old r) (hOldNest r) (hOldFace r)
    (fun j => (hOldWidth r j 0).2) (hOldLateral r) hOldFits
  have getReceiver (r : ↥J) : ∃ X : ExteriorReceiver P M a K packetGap (R r),
      X.axis = 0 ∧ X.reflected = upper r ∧ X.height = packetHeight ∧
      FiniteRegionTiling P (((R r).finsetCells \ Finset.univ.biUnion (fun j => (old r j).finsetCells)) ∪ X.output) := by
    rw [hSource r]
    obtain ⟨X, _, hAxis, hRef, hH, _, hTile, _⟩ := nativeInit packetGap packetHeight mesh hOldGap hPacketHeight hOldMesh hSpan
      (p r) (backwards r) (boundaryNativeStart B mesh (upper r)) mesh (oldN r) (old r)
      le_rfl (hCount r) (hOldData r).1
      (fun j k => ⟨(Int.ofNat_le.mpr (show mn ≤ minimum by dsimp [minimum]; omega)).trans (hOldWidth r j k).1,
        (hOldWidth r j k).2⟩) (hOldData r).2.1 (hOldData r).2.2.1 (hOldData r).2.2.2 (hOldSep r) (upper r)
    exact ⟨X, hAxis, hRef, hH, hTile⟩
  choose X hAxis hRef hH hNative using getReceiver
  have hReceive (r : ↥J) : (X r).height ≤ C ∧
      if (X r).reflected then B.lower (X r).axis < (R r).lower (X r).axis
        else (R r).upper (X r).axis < B.upper (X r).axis := by
    refine ⟨(hH r).trans_le hPacketC, ?_⟩
    rw [hAxis r, hRef r, hSource r]
    exact (G r).free_end
  have hB (j : Fin 3) : (C : ℤ) ≤ B.upper j - B.lower j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · have hh := hMovie
      push_cast at hh
      omega
    · have hh := hLateral k
      push_cast at hh
      omega
  obtain ⟨hOutput, hOutputPair, hBulk⟩ := bulkInit packetGap C hGap hCoarse B W I J R X hJI hNV hNR
    hB hRegular hConnected hNE hRInside hRInner hRNS hRLower hRUpper hRPair hRAvoid hReceive
  have hReserved : (I \ J).biUnion (fun r => (R r).finsetCells) = (I \ J).biUnion (fun r => (foreign r).finsetCells) := by
    apply Finset.biUnion_congr rfl
    intro r hr
    rw [hForeign r (Finset.mem_sdiff.mp hr).2]
  have hWhole' : finiteRegionCharge P
      (B.finsetCells \ (((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ (I \ J).biUnion fun r => (R r).finsetCells) ∪ holes)) = 0 := by
    simpa only [hReserved] using hWhole
  have hFinish := FiniteRegionTiling.close_groupedReceiverExterior B.finsetCells
    (Finset.univ.biUnion fun v => (W v).finsetCells) I J (fun r => (R r).finsetCells)
    (fun r => Finset.univ.biUnion fun j => (old r j).finsetCells) (fun r => (X r).output)
    hJI (fun r hr => (hRInside r hr).finsetCells_subset)
    (fun r hr s hs hrs => (hRPair hr hs hrs).disjoint_finsetCells (by positivity))
    (fun r hr => by
      apply Finset.disjoint_left.mpr
      intro u hu hw
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hw
      exact Finset.disjoint_left.mp ((hRAvoid r hr v).disjoint_finsetCells (by positivity)) hu hv)
    (fun r u hu => by
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
      have hp := ((hOldData r).1 j).finsetCells_subset hj
      rw [← tailPrismCells_box] at hp
      obtain ⟨hl, hh, ht⟩ := (mem_tailPrismCells _ _ _ u).mp hp
      change u ∈ (R r).finsetCells
      rw [hSource r]
      change u ∈ (bidirectionalNativeRoom mesh (p r) (backwards r) (boundaryNativeStart B mesh (upper r)) mesh).finsetCells
      rw [bidirectionalNativeRoom, ← tailPrismCells_box, ← bidirectionalNative_cells]
      exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh,
        TerminalEscapes.piece_subset_cells mesh (square mesh (p r)) (bidirectionalNativeTarget mesh (p r) (backwards r)) (p r 1) 0
          (TerminalEscapes.source_mem mesh (square mesh (p r)) (p r 1) ht)⟩)
    hNative hOutput hOutputPair hBulk hWhole'
  simpa only [hReserved] using hFinish

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveBoundaryGroupedSources_three_p2mProof_d6ac4c795f34 := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveBoundaryGroupedSources_three_p2mProof_d6ac4c795f34
