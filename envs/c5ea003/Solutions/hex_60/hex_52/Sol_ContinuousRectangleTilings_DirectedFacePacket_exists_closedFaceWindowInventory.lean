-- Prove2me | solution 1 for ContinuousRectangleTilings.DirectedFacePacket.exists_closedFaceWindowInventory
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:02:35.664617+00:00
-- url     : https://prove2.me/submissions/39793c2d-4d07-45f8-98b1-e46bc3bb26d0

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
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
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

/-! Literal packet fragments in a partial coarse receiver window. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- The target fragments fit in a coarse cell through their actual
frame window. The coarse cell need not contain the whole target box:
its normal interval contains the target interval, and its tangential
intervals contain the packet frame. -/
theorem DirectedFacePacket.exists_closedFaceWindowInventory_p2mProof_bec3137d1b73
    {P : Finset (Box 3)} {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a K gap clear : ℕ} {src dst : V}
    (W : OrientedFatFaceFrame cell (a * M + gap) src dst)
    {q : RectangleChargeRing P}
    (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap) (ha : 0 < a)
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (v : Fin A.count) (upper : Bool) (hGap : clear ≤ gap)
    (hNormal : (A.cell v).lower W.frame.axis ≤ (cell dst).lower W.frame.axis ∧
      (cell dst).upper W.frame.axis ≤ (A.cell v).upper W.frame.axis)
    (hTangent : ∀ j ≠ W.frame.axis, (A.cell v).lower j ≤ W.frame.box.lower j ∧
      W.frame.box.upper j ≤ (A.cell v).upper j)
    (hLevel : W.frame.level = if upper then (cell dst).upper W.frame.axis
      else (cell dst).lower W.frame.axis)
    (hShared : if upper then (cell dst).upper W.frame.axis = (A.cell v).upper W.frame.axis
      else (cell dst).lower W.frame.axis = (A.cell v).lower W.frame.axis)
    (hClosed : A.closedFace v W.frame.axis upper)
    (hPos : (cell dst).lower W.frame.axis < (cell dst).upper W.frame.axis) :
    ∃ H : Fin packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = (cell dst).finsetCells ∩ packet.region ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clear v (H p)) ∧
      Pairwise (fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
  obtain ⟨H, hUnion, hNest, hWidths, hBoundary, hSep⟩ := packet.exists_targetFragmentInventory W ha
  have hClear : (clear : ℤ) ≤ (gap : ℤ) := Int.ofNat_le.mpr hGap
  have hFrame (p : Fin packet.count) (j : Fin 3) :
      W.frame.box.lower j + (gap : ℤ) ≤ (H p).lower j ∧
      (H p).upper j + (gap : ℤ) ≤ W.frame.box.upper j := by
    have hSub : (H p).finsetCells ⊆ (W.trim (a * M) gap le_rfl).frame.box.finsetCells := by
      intro x hx
      exact packet.inside (Finset.mem_inter.mp (hUnion ▸ Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_univ _, hx⟩)).2
    have hNonempty (j : Fin 3) : (H p).lower j < (H p).upper j := by
      have hh := (hWidths p j).1
      have hapos := Int.natCast_pos.mpr ha
      omega
    have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hNonempty hSub j
    have hh := W.frame.trim_clearance (a * M) gap le_rfl j
    change W.frame.box.lower j + (gap : ℤ) ≤ ((W.trim (a * M) gap le_rfl).frame.box).lower j ∧
      ((W.trim (a * M) gap le_rfl).frame.box).upper j + (gap : ℤ) ≤ W.frame.box.upper j at hh
    omega
  refine ⟨H, hUnion, ?_, hWidths, ?_, ?_⟩
  · intro p j
    have hp := hNest p j
    by_cases hj : j = W.frame.axis
    · subst j
      exact ⟨hNormal.1.trans hp.1, hp.2.1, hp.2.2.trans hNormal.2⟩
    · have hf := hFrame p j
      have ht := hTangent j hj
      have hg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
      exact ⟨by omega, hp.2.1, by omega⟩
  · intro p j
    have hFr := hFrame p j
    by_cases hj : j = W.frame.axis
    · subst j
      have hInc := (W.key_pair dst).mpr (Or.inr rfl)
      have hDepthNonneg : (0 : ℤ) ≤ ((a * M + gap : ℕ) : ℤ) := Int.natCast_nonneg _
      have hNear := hBoundary p W.frame.axis
      cases upper
      · simp only [Bool.false_eq_true, if_false] at hLevel hShared
        have hOwner : dst = W.frame.upperCell := hInc.resolve_left (by
          intro h
          have he := (congrArg (fun u => (cell u).upper W.frame.axis) h).trans W.frame.lowerFace
          omega)
        have hOpposite := W.frame.upperDepth
        rw [← hOwner] at hOpposite
        refine ⟨hNear.1.imp (fun h => ⟨h.trans hShared, hClosed⟩) (fun h => by omega),
          Or.inr (by omega)⟩
      · simp only [if_true] at hLevel hShared
        have hOwner : dst = W.frame.lowerCell := hInc.resolve_right (by
          intro h
          have he := (congrArg (fun u => (cell u).lower W.frame.axis) h).trans W.frame.upperFace
          omega)
        have hOpposite := W.frame.lowerDepth
        rw [← hOwner] at hOpposite
        refine ⟨Or.inr (by omega),
          hNear.2.imp (fun h => ⟨h.trans hShared, hClosed⟩) (fun h => by omega)⟩
    · have ht := hTangent j hj
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  · intro p r hpr
    obtain ⟨j, hj⟩ := hSep hpr
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.DirectedFacePacket.exists_closedFaceWindowInventory_p2mProof_bec3137d1b73 := @ContinuousRectangleTilings.DirectedFacePacket.exists_closedFaceWindowInventory_p2mProof_bec3137d1b73
