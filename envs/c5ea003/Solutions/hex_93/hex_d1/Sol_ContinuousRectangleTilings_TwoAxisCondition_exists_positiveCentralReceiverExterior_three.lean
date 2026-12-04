-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveCentralReceiverExterior_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:06:33.65493+00:00
-- url     : https://prove2.me/submissions/bc717668-b3c7-4078-b94a-92e3ab0e7295

import Mathlib.Data.Finset.Max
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Theorems.hex_23.hex_88.Thm_ContinuousRectangleTilings_DirectedFacePacket_exists_closedFaceTargetInventory
import Theorems.hex_1c.hex_b6.Thm_ContinuousRectangleTilings_ExteriorFatChart_closedFace_of_full_obstacle
import Theorems.hex_91.hex_88.Thm_ContinuousRectangleTilings_exists_centralForeignChart_with_collars

/-! The common projected exterior absorbs literal outgoing receiver fragments. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes ProjectedRodExterior



namespace ExteriorReceiver

variable {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}











theorem collarChoice_spec (X : ExteriorReceiver P M a K gap R) (E : HalfOpenLatticeBox 3)
    (hR : ∀ j, R.lower j < R.upper j)
    (hDepth : if X.reflected then (X.height : ℤ) ≤ R.lower X.axis - E.lower X.axis
      else (X.height : ℤ) ≤ E.upper X.axis - R.upper X.axis) :
    AnnularGridValid E R X.collarChoice ∧
    X.receivingBox.IsNestedIn (annularGridCell E R X.collarChoice) ∧
    (if X.reflected then (annularGridCell E R X.collarChoice).upper X.axis = R.lower X.axis
      else (annularGridCell E R X.collarChoice).lower X.axis = R.upper X.axis) ∧
    ∀ j ≠ X.axis, (annularGridCell E R X.collarChoice).lower j = R.lower j ∧
      (annularGridCell E R X.collarChoice).upper j = R.upper j := by
  let cell := annularGridCell E R X.collarChoice
  have hHeight : (0 : ℤ) < (X.height : ℤ) := Int.natCast_pos.mpr X.height_pos
  have hTan (j : Fin 3) (hj : j ≠ X.axis) :
      cell.lower j = R.lower j ∧ cell.upper j = R.upper j := by
    simp only [cell, annularGridCell, collarChoice, Function.update_of_ne hj, annularGridInterval, and_self]
  have hNorm :
      cell.lower X.axis = (if X.reflected then E.lower X.axis else R.upper X.axis) ∧
      cell.upper X.axis = (if X.reflected then R.lower X.axis else E.upper X.axis) := by
    unfold cell
    cases h : X.reflected <;>
      simp only [annularGridCell, collarChoice, Function.update_self, h, Bool.not_true, Bool.not_false,
        annularGridInterval, Bool.false_eq_true, if_true, if_false, and_self]
  refine ⟨⟨fun j => ?_, ⟨X.axis, by simp [collarChoice]⟩⟩, ?_, ?_, hTan⟩
  · change cell.lower j < cell.upper j
    by_cases hj : j = X.axis
    · subst j
      obtain ⟨hl, hu⟩ := hNorm
      cases h : X.reflected <;> simp [h] at hl hu hDepth <;> omega
    · rw [(hTan j hj).1, (hTan j hj).2]
      exact hR j
  · intro j
    by_cases hj : j = X.axis
    · subst j
      have hL := R.farLayerBox_normal_lower X.axis X.reflected X.height
      have hU := R.farLayerBox_normal_upper X.axis X.reflected X.height
      change X.receivingBox.lower X.axis = _ at hL
      change X.receivingBox.upper X.axis = _ at hU
      obtain ⟨hl, hu⟩ := hNorm
      change cell.lower X.axis ≤ X.receivingBox.lower X.axis ∧
        X.receivingBox.lower X.axis ≤ X.receivingBox.upper X.axis ∧
        X.receivingBox.upper X.axis ≤ cell.upper X.axis
      cases h : X.reflected <;> simp [h] at hl hu hDepth hL hU <;> omega
    · have hn := hR j
      rw [(hTan j hj).1, (hTan j hj).2]
      simpa only [receivingBox, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab,
        Function.update_of_ne hj, le_refl, true_and, and_true] using hn.le
  · obtain ⟨hl, hu⟩ := hNorm
    cases h : X.reflected <;> simp [h] at hl hu ⊢
    · exact hl
    · exact hu

theorem exists_markedFragments (X : ExteriorReceiver P M a K gap R) (ha : 0 < a)
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (hFat : 0 < fat) (v : Fin A.count) (E : HalfOpenLatticeBox 3)
    (hv : A.cell v = annularGridCell E R X.collarChoice)
    (hOmit : Disjoint region R.finsetCells) (hR : ∀ j, R.lower j < R.upper j)
    (hDepth : if X.reflected then (X.height : ℤ) ≤ R.lower X.axis - E.lower X.axis
      else (X.height : ℤ) ≤ E.upper X.axis - R.upper X.axis)
    {clear : ℕ} (hClear : clear ≤ gap) :
    ∃ H : Fin X.packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = X.output ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clear v (H p)) ∧
      (Pairwise fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
  obtain ⟨_, hn, hm, ht⟩ := X.collarChoice_spec E hR hDepth
  have hA := X.frame_axis
  have hF := X.frame_level
  have hl := R.farLayerBox_normal_lower X.axis X.reflected X.height
  have hu := R.farLayerBox_normal_upper X.axis X.reflected X.height
  change X.receivingBox.lower X.axis = _ at hl
  change X.receivingBox.upper X.axis = _ at hu
  have hHeight : (0 : ℤ) < (X.height : ℤ) := Int.natCast_pos.mpr X.height_pos
  have hPos : X.receivingBox.lower X.axis < X.receivingBox.upper X.axis := by
    cases h : X.reflected <;> simp [h] at hl hu <;> omega
  have hClose := A.closedFace_of_full_obstacle hFat v R X.axis X.reflected hOmit hR
    (fun j hj => by rw [hv, (ht j hj).1, (ht j hj).2]; exact ⟨le_rfl, le_rfl⟩)
    (by rw [hv]; exact hm)
  refine X.packet.exists_closedFaceTargetInventory X.frame ha A v X.reflected hClear
    (by rw [hv]; exact hn) ?_ ?_ (hA.symm ▸ hClose)
    (by change X.receivingBox.lower X.frame.frame.axis < X.receivingBox.upper X.frame.frame.axis; rwa [hA])
  · change X.frame.frame.level = if X.reflected then X.receivingBox.upper X.frame.frame.axis
      else X.receivingBox.lower X.frame.frame.axis
    rw [hA]
    by_cases h : X.reflected = true
    · simp only [if_pos h] at hu hF ⊢
      exact hF.trans hu.symm
    · simp only [if_neg h] at hl hF ⊢
      exact hF.trans hl.symm
  · change if X.reflected then X.receivingBox.upper X.frame.frame.axis = (A.cell v).upper X.frame.frame.axis
      else X.receivingBox.lower X.frame.frame.axis = (A.cell v).lower X.frame.frame.axis
    rw [hA, hv]
    cases h : X.reflected <;> simp [h] at hl hu hm ⊢
    · exact hl.trans hm.symm
    · exact hu.trans hm.symm

end ExteriorReceiver

/-- Fill the exterior of the regular network and raw reserved boxes.
Native outgoing fragments are omitted in their literal coordinates.
The coarse chart, local collar cells and positive tiling are all
constructed from the given boxes. -/
theorem TwoAxisCondition.exists_positiveCentralReceiverExterior_three_p2mProof_394709b778d8
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (a K NW NR : ℕ), minimum ≤ a →
      ∃ fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap C : ℕ, clear ≤ gap → 27 * fat < C →
      ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
        (I J : Finset ι) (R : ι → HalfOpenLatticeBox 3)
        (X : ∀ r : ↥J, ExteriorReceiver P M a K gap (R r)),
      J ⊆ I → Fintype.card V ≤ NW → I.card ≤ NR →
      (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∀ v, HasRegularEndpoints B C (W v)) →
      RegionPathConnected LatticeUnitAdjacent
        (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))) →
      (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty →
      (∀ r ∈ I, (R r).IsNestedIn B) →
      (∀ r ∈ I, ∀ j, (C : ℤ) ≤ (R r).upper j - (R r).lower j) →
      (∀ r ∈ I, NonspanningTwo B (R r)) →
      (∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j) →
      (∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j) →
      ((I : Set ι).Pairwise fun r t => (R r).SeparatedBy (R t) (6 * (C : ℤ) + 1)) →
      (∀ r ∈ I, ∀ v, (R r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) →
      (∀ r, (X r).height ≤ C ∧ if (X r).reflected then B.lower (X r).axis < (R r).lower (X r).axis
        else (R r).upper (X r).axis < B.upper (X r).axis) →
      let exterior := B.finsetCells \
        ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (R r).finsetCells)
      let outputs := (Finset.univ : Finset ↥J).biUnion (fun r => (X r).output)
      outputs ⊆ exterior ∧ (Pairwise fun r s : ↥J => Disjoint (X r).output (X s).output) ∧
      (finiteRegionCharge P (exterior \ outputs) = 0 → FiniteRegionTiling P (exterior \ outputs)) := by
  classical
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveExteriorFatChart_faceHoles_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, ?_⟩
  intro a K NW NR hMinA
  let N := ((2 * (NW + NR) + 2) * (2 * (NW + NR) + 2)) ^ 3 + 27 * NR
  obtain ⟨fat, clear, hFat, hClear, fill⟩ := fill N K (2 * (a * M))
  refine ⟨fat, clear, hFat, hClear, ?_⟩
  intro gap C hGap hCoarse V ι _ B W I J R X hJI hNW hNR hB hW hConn hNE
    hNest hInner hNS hLower hUpper hPair hAvoid hReceive exterior outputs
  have hC : 0 < C := by omega
  have ha : 0 < a := hMin.trans_le hMinA
  obtain ⟨A, hCount, E, hNestE, hEPair, hCollar, hCells⟩ := exists_centralForeignChart_with_collars
    fat C hFat hC hCoarse B W I R hB hW hConn hNE hNest hInner hNS hLower hUpper hPair hAvoid
  have hPos (r : ↥J) (j : Fin 3) : (R r).lower j < (R r).upper j := by
    have hh := hInner r.val (hJI r.property) j
    have hCp := Int.natCast_pos.mpr hC
    omega
  have hDepth (r : ↥J) :
      if (X r).reflected then ((X r).height : ℤ) ≤ (R r).lower (X r).axis - (E r).lower (X r).axis
      else ((X r).height : ℤ) ≤ (E r).upper (X r).axis - (R r).upper (X r).axis := by
    obtain ⟨hh, hSide⟩ := hReceive r
    have hColl := hCollar r.val (hJI r.property) (X r).axis
    have hd : ((X r).height : ℤ) ≤ (C : ℤ) := Int.ofNat_le.mpr hh
    cases h : (X r).reflected
    · have hside : (R r).upper (X r).axis < B.upper (X r).axis := by simpa only [h, Bool.false_eq_true, if_false] using hSide
      simpa only [h, Bool.false_eq_true, if_false] using hd.trans (hColl.2 hside)
    · have hside : B.lower (X r).axis < (R r).lower (X r).axis := by simpa only [h, if_true] using hSide
      simpa only [h, if_true] using hd.trans (hColl.1 hside)
  have hValid (r : ↥J) := ((X r).collarChoice_spec (E r) (hPos r) (hDepth r)).1
  choose index hIndex using fun r : ↥J => hCells r.val (hJI r.property) (X r).collarChoice (hValid r)
  have hCellE (r : ↥J) : (A.cell (index r)).finsetCells ⊆ (E r).finsetCells := by
    intro x hx
    rw [hIndex r] at hx
    have hX : x ∈ (annularGridChoices (E r) (R r)).biUnion
        (fun c => (annularGridCell (E r) (R r) c).finsetCells) :=
      Finset.mem_biUnion.mpr ⟨_, (mem_annularGridChoices _ _ _).mpr (hValid r), hx⟩
    rw [annularGridCells_cover (hNestE r.val (hJI r.property))] at hX
    exact (Finset.mem_sdiff.mp hX).1
  have hInj : Function.Injective index := by
    intro r s he
    by_contra hne
    let x := (A.cell (index r)).lower
    have hx : x ∈ (A.cell (index r)).finsetCells := by
      apply ((A.cell (index r)).mem_finsetCells_iff x).mpr
      intro j
      have hw := A.width (index r) j
      have hf := Int.natCast_pos.mpr hFat
      change (A.cell (index r)).lower j ≤ (A.cell (index r)).lower j ∧
        (A.cell (index r)).lower j < (A.cell (index r)).upper j
      exact ⟨le_rfl, by omega⟩
    exact Finset.disjoint_left.mp
      ((hEPair (hJI r.property) (hJI s.property)
        (fun h => hne (Subtype.ext h))).disjoint_finsetCells (by norm_num))
      (hCellE r hx) (hCellE s (he ▸ hx))
  have hOmit (r : ↥J) : Disjoint exterior (R r).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx hr
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨r.val, hJI r.property, hr⟩))
  choose holes hLit hNested hWidth hHoleClear hSep using fun r : ↥J =>
    (X r).exists_markedFragments ha A (Int.natCast_pos.mpr hFat) (index r) (E r) (hIndex r)
      (hOmit r) (hPos r) (hDepth r) hGap
  have hOutSub : outputs ⊆ exterior := by
    intro x hx
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hx
    rw [← hLit r] at hr
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hr
    exact A.cell_subset (index r) ((hNested r p).finsetCells_subset hp)
  have hOutPair : Pairwise fun r s : ↥J => Disjoint (X r).output (X s).output := by
    intro r s hrs
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [← hLit r] at hx
    rw [← hLit s] at hy
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hy
    exact Set.disjoint_left.mp (A.disjoint (hInj.ne hrs))
      (((A.cell (index r)).mem_finsetCells_iff x).mp ((hNested r p).finsetCells_subset hp))
      (((A.cell (index s)).mem_finsetCells_iff x).mp ((hNested s q).finsetCells_subset hq))
  refine ⟨hOutSub, hOutPair, fun hZero => ?_⟩
  let regionAt (v : Fin A.count) := ((Finset.univ : Finset ↥J).filter fun r => index r = v).biUnion
    (fun r => (X r).output)
  have perCell (v : Fin A.count) : ∃ (n : ℕ) (H : Fin n → HalfOpenLatticeBox 3),
      n ≤ K ∧ (Finset.univ.biUnion fun p => (H p).finsetCells) = regionAt v ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ ((2 * (a * M) : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clear v (H p)) ∧
      (Pairwise fun p q => (H p).SeparatedBy (H q) (clear : ℤ)) := by
    by_cases h : ∃ r, index r = v
    · obtain ⟨r, rfl⟩ := h
      have hs : ((Finset.univ : Finset ↥J).filter fun t => index t = index r) = {r} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact hInj.eq_iff
      refine ⟨_, holes r, (X r).packet.count_le, ?_, hNested r, ?_, hHoleClear r, hSep r⟩
      · unfold regionAt
        rw [hs, Finset.singleton_biUnion]
        exact hLit r
      · exact fun p j => ⟨(Int.ofNat_le.mpr hMinA).trans (hWidth r p j).1, by
          push_cast
          simpa only [Nat.cast_mul] using (hWidth r p j).2⟩
    · have hs : ((Finset.univ : Finset ↥J).filter fun r => index r = v) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hr
        exact h ⟨r, (Finset.mem_filter.mp hr).2⟩
      refine ⟨0, Fin.elim0, Nat.zero_le _, ?_, fun p => Fin.elim0 p, fun p => Fin.elim0 p,
        fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
      unfold regionAt
      rw [hs, Finset.biUnion_empty]
      simp
  choose n H hN hLiteral hNesting hThickness hClearance hSeparate using perCell
  have hExact : Finset.univ.biUnion (fun v => Finset.univ.biUnion (fun p => (H v p).finsetCells)) = outputs := by
    ext x
    simp only [hLiteral, regionAt, outputs, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun ⟨_, r, _, hx⟩ => ⟨r, hx⟩, fun ⟨r, hx⟩ => ⟨index r, r, rfl, hx⟩⟩
  have hNBound : A.count ≤ N := by
    have hLine : 2 * (Fintype.card V + I.card) + 2 ≤ 2 * (NW + NR) + 2 := by omega
    have hNat : ((2 * (Fintype.card V + I.card) + 2) * (2 * (Fintype.card V + I.card) + 2)) ^ 3 ≤
        ((2 * (NW + NR) + 2) * (2 * (NW + NR) + 2)) ^ 3 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul hLine hLine) _
    exact hCount.trans (Nat.add_le_add hNat (Nat.mul_le_mul_left 27 hNR))
  have hFinish := fill A n H hNBound hN hNesting hThickness hClearance hSeparate
  dsimp only at hFinish
  rw [hExact] at hFinish
  exact hFinish hZero

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveCentralReceiverExterior_three_p2mProof_394709b778d8 := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveCentralReceiverExterior_three_p2mProof_394709b778d8
