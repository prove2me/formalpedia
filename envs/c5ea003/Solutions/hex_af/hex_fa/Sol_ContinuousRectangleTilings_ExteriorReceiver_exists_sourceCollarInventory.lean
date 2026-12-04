-- Prove2me | solution 1 for ContinuousRectangleTilings.ExteriorReceiver.exists_sourceCollarInventory
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:11:09.487067+00:00
-- url     : https://prove2.me/submissions/7b35b5ec-b730-497f-a0e3-b0041d9fa383

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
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
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_52.hex_da.Def_RectangleTilingsProducerCollarInventory
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Read an incoming receiver packet as literal physical old holes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- A packet through its trimmed window leaves a bounded collection
of literal source-face holes. Their exact bounds apply in the source
cell's original coordinates, for either orientation of the frame. -/
theorem DirectedFacePacket.exists_sourceFragmentInventory
    {P : Finset (Box 3)} {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a K gap : ℕ} {src dst : V} (W : OrientedFatFaceFrame cell (a * M + gap) src dst)
    {q : RectangleChargeRing P}
    (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap) (ha : 0 < a) :
    ∃ H : Fin packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = (cell src).finsetCells ∩ packet.region ∧
      (∀ p, (H p).IsNestedIn (cell src)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p j, ((H p).lower j = (cell src).lower j ∨ (gap : ℤ) ≤ (H p).lower j - (cell src).lower j) ∧
        ((H p).upper j = (cell src).upper j ∨ (gap : ℤ) ≤ (cell src).upper j - (H p).upper j)) ∧
      (Pairwise fun p r => (H p).SeparatedBy (H r) (gap : ℤ)) := by
  classical
  let F : RoutedFragmentHoles.Family (E := Unit) P cell M a K gap :=
    { source := fun _ => src
      target := fun _ => dst
      outer := fun _ => W
      charge := fun _ => q
      packet := fun _ => packet }
  let I (j : Fin packet.count) : F.Index := ⟨(), j⟩
  let H (j : Fin packet.count) := F.box src (I j)
  have hHere : src = W.frame.lowerCell ∨ src = W.frame.upperCell :=
    (W.key_pair src).mpr (Or.inl rfl)
  have hMem (j : Fin packet.count) : I j ∈ F.indices src := (F.mem_indices _ _).mpr hHere
  have hUnique : Pairwise (fun i j : Unit => Disjoint (F.outer i).frame.box.cells (F.outer j).frame.box.cells) := by
    intro i j hn
    exact (hn (Subsingleton.elim i j)).elim
  refine ⟨H, ?_, fun j => F.box_nested ha _ _ (hMem j),
    fun j k => ⟨(F.thickness _ _ k).1, (F.thickness src (I j) k).2.1⟩,
    fun j k => F.boundary_clearance ha _ _ (hMem j) k, ?_⟩
  · exact (F.literal src () hHere).symm
  · intro j k hjk
    have hn : I j ≠ I k := by
      intro he
      apply hjk
      cases he
      rfl
    exact F.separated ha hUnique src (hMem j) (hMem k) hn

end ContinuousRectangleTilings

end

/-! Read the actual outgoing packet in the receiving regular box. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- The positive packet gives literal outgoing holes in its target cell.
This is the same geometric inventory as the source record after
reversing the directed incidence and charge. -/
theorem DirectedFacePacket.exists_targetFragmentInventory
    {P : Finset (Box 3)} {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a K gap : ℕ} {src dst : V} (W : OrientedFatFaceFrame cell (a * M + gap) src dst)
    {q : RectangleChargeRing P}
    (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap) (ha : 0 < a) :
    ∃ H : Fin packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = (cell dst).finsetCells ∩ packet.region ∧
      (∀ p, (H p).IsNestedIn (cell dst)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p j, ((H p).lower j = (cell dst).lower j ∨ (gap : ℤ) ≤ (H p).lower j - (cell dst).lower j) ∧
        ((H p).upper j = (cell dst).upper j ∨ (gap : ℤ) ≤ (cell dst).upper j - (H p).upper j)) ∧
      (Pairwise fun p r => (H p).SeparatedBy (H r) (gap : ℤ)) := by
  let X : OrientedFatFaceFrame cell (a * M + gap) dst src := ⟨W.frame, W.incident.symm⟩
  let Q : DirectedFacePacket (K := K) P (X.trim (a * M) gap le_rfl) (-q) gap :=
    { count := packet.count
      count_le := packet.count_le
      boxes := packet.boxes
      disjoint := packet.disjoint
      separated := packet.separated
      thickness := packet.thickness
      cross := packet.cross
      inside := packet.inside
      incident := by rw [Finset.union_comm]; exact packet.incident
      positive := packet.positive
      sourceCharge := by rw [neg_neg]; exact packet.targetCharge
      targetCharge := packet.sourceCharge }
  exact Q.exists_sourceFragmentInventory X ha

end ContinuousRectangleTilings

end

/-! The unchanged actual output of a cap/native producer is a legal old
inventory in a one-sided collar starting at the producer's literal face. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings

theorem DirectedFacePacket.target_inventory_with_frame_margin
    {P : Finset (Box 3)} {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a K gap : ℕ} {src dst : V}
    (W : OrientedFatFaceFrame cell (a * M + gap) src dst) {q : RectangleChargeRing P}
    (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap) (ha : 0 < a) :
    ∃ H : Fin packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = (cell dst).finsetCells ∩ packet.region ∧
      (∀ p, (H p).IsNestedIn (cell dst)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p j, ((H p).lower j = (cell dst).lower j ∨ (gap : ℤ) ≤ (H p).lower j - (cell dst).lower j) ∧
        ((H p).upper j = (cell dst).upper j ∨ (gap : ℤ) ≤ (cell dst).upper j - (H p).upper j)) ∧
      Pairwise (fun p r => (H p).SeparatedBy (H r) (gap : ℤ)) ∧
      ∀ p j, W.frame.box.lower j + (gap : ℤ) ≤ (H p).lower j ∧
        (H p).upper j + (gap : ℤ) ≤ W.frame.box.upper j := by
  classical
  obtain ⟨H, hLiteral, hNested, hWidths, hBoundary, hSep⟩ := packet.exists_targetFragmentInventory W ha
  refine ⟨H, hLiteral, hNested, hWidths, hBoundary, hSep, ?_⟩
  intro p j
  have hSub : (H p).finsetCells ⊆ (W.trim (a * M) gap le_rfl).frame.box.finsetCells := by
    intro u hu
    exact packet.inside (Finset.mem_inter.mp (hLiteral ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩)).2
  have hPositive (j : Fin 3) : (H p).lower j < (H p).upper j := by
    have hh := (hWidths p j).1
    have hp := Int.natCast_pos.mpr ha
    omega
  have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPositive hSub j
  have hg := W.frame.trim_clearance (a * M) gap le_rfl j
  change W.frame.box.lower j + (gap : ℤ) ≤ ((W.trim (a * M) gap le_rfl).frame.box).lower j ∧
    ((W.trim (a * M) gap le_rfl).frame.box).upper j + (gap : ℤ) ≤ W.frame.box.upper j at hg
  omega



theorem ExteriorReceiver.exists_sourceCollarInventory_p2mProof_122eee246456
    {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}
    (X : ExteriorReceiver P M a K gap R) (ha : 0 < a) (hAxis : X.axis = 0)
    (hDepth : a * M + gap ≤ X.height) (height clear : ℕ) (hHeight : X.height ≤ height) (hClear : clear ≤ gap)
    (T : HalfOpenLatticeBox 2)
    (hFrame : ∀ j, T.lower j ≤ X.frame.frame.box.lower j.succ ∧ X.frame.frame.box.upper j.succ ≤ T.upper j) :
    let start := X.sourceCollarStart height
    let collar := tailPrismBox start height T
    ∃ H : Fin X.packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = X.output ∧
      (∀ p, (H p).IsNestedIn collar) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p, (H p).lower 0 = start ∨ (clear : ℤ) ≤ (H p).lower 0 - start) ∧
      (∀ p, (H p).upper 0 = start + (height : ℤ) ∨ (clear : ℤ) ≤ start + (height : ℤ) - (H p).upper 0) ∧
      (∀ p j, (clear : ℤ) ≤ (H p).lower j.succ - T.lower j ∧
        (clear : ℤ) ≤ T.upper j - (H p).upper j.succ) ∧
      Pairwise (fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
  classical
  intro start collar
  obtain ⟨H, hLiteral, hNest, hWidths, hBoundary, hSep, hMargin⟩ :=
    X.packet.target_inventory_with_frame_margin X.frame ha
  have hFA := X.frame_axis.trans hAxis
  have hLevel : X.frame.frame.level = if X.reflected then R.lower 0 else R.upper 0 := by
    simpa only [hAxis] using X.frame_level
  have hBoxLow := X.frame.frame.boxLower
  have hBoxHigh := X.frame.frame.boxUpper
  rw [hFA] at hBoxLow hBoxHigh
  have hClearInt := Int.ofNat_le.mpr hClear
  have hHeightInt := Int.ofNat_le.mpr hHeight
  have hDepthInt := Int.ofNat_le.mpr hDepth
  push_cast at hDepthInt
  have hNormal (p : Fin X.packet.count) :
      ((H p).lower 0 = start ∨ (clear : ℤ) ≤ (H p).lower 0 - start) ∧
      ((H p).upper 0 = start + (height : ℤ) ∨ (clear : ℤ) ≤ start + (height : ℤ) - (H p).upper 0) := by
    have hb := hBoundary p 0
    have hm := hMargin p 0
    have hn := hNest p 0
    cases hr : X.reflected <;>
      simp only [hr, Bool.false_eq_true, if_false, if_true] at hLevel <;>
      simp [hAxis, hr, HalfOpenLatticeBox.farLayerBox,
        HalfOpenLatticeBox.axisSlab] at hb hn <;>
      simp only [start, ExteriorReceiver.sourceCollarStart, hr, Bool.false_eq_true, if_false, if_true]
    · refine ⟨hb.1.imp id (fun hh => hClearInt.trans hh), Or.inr ?_⟩
      rw [hLevel] at hBoxHigh
      omega
    · refine ⟨Or.inr ?_, ?_⟩
      · rw [hLevel] at hBoxLow
        omega
      · rcases hb.2 with he | hg
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
  have hLateral (p : Fin X.packet.count) (j : Fin 2) :
      (clear : ℤ) ≤ (H p).lower j.succ - T.lower j ∧ (clear : ℤ) ≤ T.upper j - (H p).upper j.succ := by
    have hf := hFrame j
    have hm := hMargin p j.succ
    omega
  refine ⟨H, hLiteral, ?_, hWidths, (fun p => (hNormal p).1), (fun p => (hNormal p).2), hLateral, ?_⟩
  · intro p j
    have hw := hWidths p j
    have hp := Int.natCast_pos.mpr ha
    refine Fin.cases ?_ (fun j => ?_) j
    · have hn := hNormal p
      have hw := hWidths p 0
      change start ≤ (H p).lower 0 ∧ (H p).lower 0 ≤ (H p).upper 0 ∧ (H p).upper 0 ≤ start + (height : ℤ)
      rcases hn.1 with hl | hl <;> rcases hn.2 with hh | hh <;> omega
    · have hn := hLateral p j
      change T.lower j ≤ (H p).lower j.succ ∧ (H p).lower j.succ ≤ (H p).upper j.succ ∧ (H p).upper j.succ ≤ T.upper j
      have hw := hWidths p j.succ
      omega
  · intro p r hpr
    obtain ⟨j, hj | hj⟩ := hSep hpr
    · exact ⟨j, Or.inl (by omega)⟩
    · exact ⟨j, Or.inr (by omega)⟩





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ExteriorReceiver.exists_sourceCollarInventory_p2mProof_122eee246456 := @ContinuousRectangleTilings.ExteriorReceiver.exists_sourceCollarInventory_p2mProof_122eee246456
