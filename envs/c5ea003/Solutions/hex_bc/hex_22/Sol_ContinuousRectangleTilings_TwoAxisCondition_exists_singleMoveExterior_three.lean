-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_singleMoveExterior_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:47:44.911243+00:00
-- url     : https://prove2.me/submissions/73c458f4-1445-407d-97c7-2f19fd756080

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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_96.hex_f5.Def_RectangleTilingsFullHeightParkingFrames
import Definitions.hex_4a.hex_53.Def_RectangleTilingsSingleMoveChargeReadback
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_90.hex_c9.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveSingleMoveChart_three

/-! Choose the actual face frames for a full-height chart. A lateral
inset of one frame depth protects every old terminal, without any
additional space depending on the number of cells. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings.ExteriorFatChart

variable {region : Finset (Site 3)} {mesh : ℤ} (A : ExteriorFatChart mesh region)



theorem faceGraph_preconnected (hm : 0 < mesh) : (A.faceGraph hm).Preconnected := by
  intro u v
  have hu : (A.faceGraph hm).Reachable A.root u :=
    (SimpleGraph.reachable_iff_reflTransGen _ _).mpr (A.connected u)
  have hv : (A.faceGraph hm).Reachable A.root v :=
    (SimpleGraph.reachable_iff_reflTransGen _ _).mpr (A.connected v)
  exact hu.symm.trans hv

theorem exists_fullHeightParking_frames (hm : 0 < mesh) (movie : Fin 3) (lo hi : ℤ)
    (hCommon : ∀ v, (A.cell v).lower movie = lo ∧ (A.cell v).upper movie = hi)
    (depth : ℕ) (hDepth : (depth : ℤ) ≤ mesh) :
    ∃ frame : ∀ u v, u < v → (A.faceGraph hm).Adj u v → OrientedFatFaceFrame A.cell depth u v,
      (∀ u v hu ha, (frame u v hu ha).frame.axis ≠ movie) ∧
      (∀ u v hu ha j, j ≠ (frame u v hu ha).frame.axis →
        mesh - 2 * (depth : ℤ) ≤
          (frame u v hu ha).frame.box.upper j - (frame u v hu ha).frame.box.lower j) ∧
      ∀ u v hu ha w (H : HalfOpenLatticeBox 3),
        H.IsNestedIn (A.cell w) →
        (∀ j ≠ movie, (A.cell w).lower j + (depth : ℤ) ≤ H.lower j ∧
          H.upper j + (depth : ℤ) ≤ (A.cell w).upper j) →
        Disjoint (frame u v hu ha).frame.box.finsetCells H.finsetCells := by
  classical
  have make (u v : Fin A.count) (ha : (A.faceGraph hm).Adj u v) :=
    exists_orientedFatFaceFrame_of_contact A.cell depth mesh ha
      (fun j => ⟨hDepth.trans (A.width u j), hDepth.trans (A.width v j)⟩)
  let frame (u v : Fin A.count) (_ : u < v) (ha : (A.faceGraph hm).Adj u v) :=
    Classical.choose (make u v ha)
  have hNormal (u v hu ha) : (frame u v hu ha).frame.axis ≠ movie := by
    intro he
    let W := (frame u v hu ha).frame
    have hb := W.lowerFace.trans W.upperFace.symm
    change W.axis = movie at he
    rw [he, (hCommon W.lowerCell).2, (hCommon W.upperCell).1] at hb
    have h := A.width W.lowerCell movie
    rw [(hCommon W.lowerCell).1, (hCommon W.lowerCell).2] at h
    omega
  refine ⟨frame, hNormal, fun u v _ ha j hj => Classical.choose_spec (make u v ha) j hj, ?_⟩
  intro u v hu ha w H hH hInset
  let W := (frame u v hu ha).frame
  have hAx : W.axis ≠ movie := hNormal u v hu ha
  apply Finset.disjoint_left.mpr
  intro p hp hOld
  have hCell := (W.box.mem_finsetCells_iff p).mp hp
  have hOldCell := ((A.cell w).mem_finsetCells_iff p).mp (hH.finsetCells_subset hOld)
  have hOwner : W.owner p = w := by
    by_contra hn
    exact Set.disjoint_left.mp (A.disjoint hn) (W.owner_mem hCell) hOldCell
  have hMargin := hInset W.axis hAx
  have hP := (H.mem_finsetCells_iff p).mp hOld W.axis
  by_cases hSide : p W.axis < W.level
  · have hHere := W.owner_normal_lower hCell hSide
    rw [hOwner] at hHere
    omega
  · have hHere := W.owner_normal_upper hCell hSide
    rw [hOwner] at hHere
    omega

end ContinuousRectangleTilings.ExteriorFatChart

end

/-! Fill a period-height exterior around the actual stationary ribs.
The only old omissions in a normal block are the two original ports
of the moving channel, if its literal interval meets that block. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_singleMoveExterior_three_p2mProof_4f661fbf5dbd {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum a : ℕ,
    0 < minimum ∧ minimum ≤ a ∧ Nat.ModEq (M : ℕ) a 1 ∧
    ∀ oldBound : ℕ, ∃ gap depth mesh : ℕ, 0 < mesh ∧
    ∀ {region : Finset (Site 3)} (A : ExteriorFatChart (mesh : ℤ) region)
      (movie : Fin 3) (time : ℤ) (height : ℕ)
      (input output : HalfOpenLatticeBox 3) (start finish : Fin A.count) (active : Prop),
    let H := fun b : Bool => if b then output else input
    let both := if active then input.finsetCells ∪ output.finsetCells else ∅
    (M : ℕ) ∣ height →
    (∀ v, (A.cell v).lower movie = time ∧ (A.cell v).upper movie = time + (height : ℤ)) →
    (active → finiteRegionCharge Q input.finsetCells + finiteRegionCharge Q output.finsetCells = 0) →
    input.SeparatedBy output (gap : ℤ) →
    (∀ b : Bool, active →
      let B := A.cell (if b then finish else start)
      (H b).IsNestedIn B ∧
      (∀ j, (minimum : ℤ) ≤ (H b).upper j - (H b).lower j ∧
        (H b).upper j - (H b).lower j ≤ (oldBound : ℤ)) ∧
      (((H b).lower movie = B.lower movie ∨ (gap : ℤ) ≤ (H b).lower movie - B.lower movie) ∧
        ((H b).upper movie = B.upper movie ∨ (gap : ℤ) ≤ B.upper movie - (H b).upper movie)) ∧
      (∀ j ≠ movie, B.lower j + (depth : ℤ) ≤ (H b).lower j ∧
        (H b).upper j + (depth : ℤ) ≤ B.upper j)) →
    FiniteRegionTiling Q (region \ both) := by
  classical
  obtain ⟨D, hD, select⟩ := hQ.exists_positiveSingleMoveChart_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, a, hMin, hMinA, haM, select⟩ := select M hM hDM
  refine ⟨minimum, a, hMin, hMinA, haM, fun oldBound => ?_⟩
  obtain ⟨K, gap, room, hroom, fill⟩ := select oldBound
  let depth := a * M + gap
  let mesh := room + 2 * depth + 2 * gap + K * (a * M + M + gap) + 1
  have hMesh : 0 < mesh := by dsimp only [mesh]; omega
  have hDepth : depth ≤ mesh := by dsimp only [mesh]; omega
  have hRoom : room ≤ mesh := by dsimp only [mesh]; omega
  have hGap : gap ≤ depth := by dsimp only [depth]; omega
  refine ⟨gap, depth, mesh, hMesh, ?_⟩
  intro region A movie time height input output start finish active H both hPeriod hFull hCancel hSep hEnd
  have hMpos := Int.ofNat_lt.mpr hMesh
  obtain ⟨frame, _, hWidth, hAvoid⟩ := A.exists_fullHeightParking_frames hMpos movie time
    (time + (height : ℤ)) hFull depth (Int.ofNat_le.mpr hDepth)
  have hMoviePeriod (v : Fin A.count) : (M : ℤ) ∣ (A.cell v).upper movie - (A.cell v).lower movie := by
    rw [(hFull v).1, (hFull v).2, add_sub_cancel_left]
    exact Int.natCast_dvd_natCast.mpr hPeriod
  have hEndOld (b : Bool) (h : active) :
      let B := A.cell (if b then finish else start)
      (H b).IsNestedIn B ∧
      (∀ j, (minimum : ℤ) ≤ (H b).upper j - (H b).lower j ∧
        (H b).upper j - (H b).lower j ≤ (oldBound : ℤ)) ∧
      (∀ j, ((H b).lower j = B.lower j ∨ (gap : ℤ) ≤ (H b).lower j - B.lower j) ∧
        ((H b).upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - (H b).upper j)) := by
    intro B
    obtain ⟨hn, hw, ht, hLat⟩ := hEnd b h
    refine ⟨hn, hw, ?_⟩
    intro j
    by_cases he : j = movie
    · subst j
      exact ht
    · obtain ⟨hl, hu⟩ := hLat j he
      have hg := Int.ofNat_le.mpr hGap
      dsimp only [B]
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  have hTile := fill A.cell (A.faceGraph hMpos) start finish movie input output active
    (A.faceGraph_preconnected hMpos start finish) A.disjoint hMoviePeriod
    (fun v j => (Int.ofNat_le.mpr hRoom).trans (A.width v j)) hCancel hSep hEndOld frame
    (fun u v hu ha j hj => by
      have h := hWidth u v hu ha j hj
      have hk : 2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
          (mesh : ℤ) - 2 * (depth : ℤ) := by
        dsimp only [mesh]
        push_cast
        omega
      exact hk.trans h)
    (fun u v hu ha => by
      by_cases h : active
      · change Disjoint (frame u v hu ha).frame.box.finsetCells both
        rw [show both = input.finsetCells ∪ output.finsetCells from if_pos h]
        exact Finset.disjoint_union_right.mpr
          ⟨hAvoid u v hu ha start input (hEnd false h).1 (hEnd false h).2.2.2,
            hAvoid u v hu ha finish output (hEnd true h).1 (hEnd true h).2.2.2⟩
      · change Disjoint (frame u v hu ha).frame.box.finsetCells both
        rw [show both = ∅ from if_neg h]
        simp)
  rwa [A.cover] at hTile

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_singleMoveExterior_three_p2mProof_4f661fbf5dbd := @ContinuousRectangleTilings.TwoAxisCondition.exists_singleMoveExterior_three_p2mProof_4f661fbf5dbd
