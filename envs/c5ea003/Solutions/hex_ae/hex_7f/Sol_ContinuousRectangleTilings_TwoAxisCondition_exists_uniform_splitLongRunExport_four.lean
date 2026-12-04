-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_splitLongRunExport_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:35:22.660478+00:00
-- url     : https://prove2.me/submissions/a5e38fcf-9d6a-4c67-8d42-fce3fc3d62b8

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_67.hex_58.Def_RectangleTilingsContractionFreeRunFrames
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_03.hex_06.Def_RectangleTilingsSplitLongRunExport
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_40.hex_25.Thm_ContinuousRectangleTilings_DirectedFacePacket_stretch_inside_longRunExit
import Theorems.hex_f9.hex_e9.Thm_ContinuousRectangleTilings_exists_singleHoleContraction
import Theorems.hex_d9.hex_43.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_filled_longHoleExport_four_withFloor_and_gap
import Theorems.hex_16.hex_d4.Thm_ContinuousRectangleTilings_HalfOpenLatticeBox_exists_two_upperExitFrames_outside_contracted_hole

/-! Stretching a bounded physical cross-section adds at most its
original width to any literal outgoing fragment. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000

noncomputable section

namespace ContinuousRectangleTilings



theorem intervalLength_le_of_strictMono (φ : ℤ → ℤ) (hφ : StrictMono φ) {a b : ℤ} (hab : a ≤ b) :
    b - a ≤ φ b - φ a := by
  apply Int.leInduction (m := a) (motive := fun u _ => u - a ≤ φ u - φ a) ?_ ?_ b hab
  · simp
  · intro u _ ih
    have h := hφ (show u < u + 1 by omega)
    omega

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.SingleHoleContraction





end ContinuousRectangleTilings.SingleHoleContraction

end

/-! Select the export windows wholly on one side of each contracted
physical interval. Stretching then preserves the literal outlet widths. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings



namespace OrientedFatFaceFrame



end OrientedFatFaceFrame

theorem OrientedFatFaceFrame.trim_outside_physical {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {D depth gap : ℕ} {s t : V} (F : OrientedFatFaceFrame cell D s t)
    (h : depth + gap ≤ D) (H : HalfOpenLatticeBox 3)
    (hF : ∀ j, F.frame.box.upper j ≤ H.lower j ∨ H.upper j ≤ F.frame.box.lower j) :
    ∀ j, (F.trim depth gap h).frame.box.upper j ≤ H.lower j ∨
      H.upper j ≤ (F.trim depth gap h).frame.box.lower j := by
  intro j
  have hTrim := F.frame.trim_clearance depth gap h j
  have h0 := Int.natCast_nonneg gap
  rcases hF j with hl | hu
  · left
    have ht : (F.trim depth gap h).frame.box.upper j + (gap : ℤ) ≤ F.frame.box.upper j := hTrim.2
    omega
  · right
    have ht : F.frame.box.lower j + (gap : ℤ) ≤ (F.trim depth gap h).frame.box.lower j := hTrim.1
    omega



theorem SingleHoleContraction.stretch_width_eq_of_outside {d M minimum : ℕ}
    {A H : HalfOpenLatticeBox d} (C : SingleHoleContraction M minimum A H)
    (j : Fin d) (lo hi : ℤ) (hOrder : lo ≤ hi)
    (hAway : hi ≤ C.hole.lower j ∨ C.hole.upper j ≤ lo) :
    C.stretch j hi - C.stretch j lo = hi - lo := by
  rcases hAway with h | h
  · rw [C.below j hi h, C.below j lo (hOrder.trans h)]
  · rw [C.above j hi (h.trans hOrder), C.above j lo h]
    ring

theorem SingleHoleContraction.trimmed_stretch_inside_frame {d M minimum : ℕ}
    {A H : HalfOpenLatticeBox d} (C : SingleHoleContraction M minimum A H) (j : Fin d)
    {fL fU tL tU pL pU gap : ℤ}
    (hGap : 0 ≤ gap) (htL : fL + gap ≤ tL) (htU : tU + gap ≤ fU)
    (hpL : C.stretch j tL ≤ pL) (hpU : pU ≤ C.stretch j tU) :
    C.stretch j fL + gap ≤ pL ∧ pU + gap ≤ C.stretch j fU := by
  have hl := intervalLength_le_of_strictMono _ (C.increasing j) (show fL ≤ tL by omega)
  have hu := intervalLength_le_of_strictMono _ (C.increasing j) (show tU ≤ fU by omega)
  exact ⟨by omega, by omega⟩

theorem SingleHoleContraction.stretched_frame_difference {d M minimum : ℕ}
    {A H : HalfOpenLatticeBox d} (C : SingleHoleContraction M minimum A H) (j : Fin d)
    {lo hi lower upper width : ℤ}
    (hOrd : lo ≤ hi) (hAway : hi ≤ C.hole.lower j ∨ C.hole.upper j ≤ lo)
    (hWidth : hi - lo ≤ width) (hLower : C.stretch j lo ≤ lower) (hUpper : upper ≤ C.stretch j hi) :
    upper - lower ≤ width := by
  have h := C.stretch_width_eq_of_outside j lo hi hOrd hAway
  omega

end ContinuousRectangleTilings

end

/-! Preserve the actual tangential margin through literal run stretching. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem SingleHoleContraction.stretchedPort_tangentWallMargin {M minimum D d gap : ℕ}
    {B physical cap : HalfOpenLatticeBox 3}
    (C : SingleHoleContraction M minimum B physical)
    (W : OrientedFatFaceFrame (fun b : Bool => if b then cap else C.base) D false true)
    (hLower : W.frame.lowerCell = false) (hDepth : d + gap ≤ D)
    (normal : Fin 4) (port : HalfOpenLatticeBox 4) (j : Fin 3) (hj : j ≠ W.frame.axis)
    (hPortL : C.stretch j ((W.frame.trim d gap hDepth).box.lower j) ≤ port.lower (normal.succAbove j))
    (hPortU : port.upper (normal.succAbove j) ≤ C.stretch j ((W.frame.trim d gap hDepth).box.upper j)) :
    ((D + gap : ℕ) : ℤ) ≤ port.lower (normal.succAbove j) - B.lower j ∧
      ((D + gap : ℕ) : ℤ) ≤ B.upper j - port.upper (normal.succAbove j) := by
  have h := W.frame.inset j hj
  simp only [hLower, Bool.false_eq_true, if_false] at h
  have hTrim := W.frame.trim_clearance d gap hDepth j
  have hSafe := C.trimmed_stretch_inside_frame j
    (fL := C.base.lower j) (fU := C.base.upper j) (gap := ((D + gap : ℕ) : ℤ))
    (Int.natCast_nonneg _)
    (by push_cast; have hL := h.1; have ht := hTrim.1; omega)
    (by push_cast; have hU := h.2.2.1; have ht := hTrim.2; omega) hPortL hPortU
  have hl : C.stretch j (C.base.lower j) = B.lower j := congrArg (fun R => R.lower j) C.ambient_exact
  have hu : C.stretch j (C.base.upper j) = B.upper j := congrArg (fun R => R.upper j) C.ambient_exact
  rw [hl, hu] at hSafe
  exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings

/-! The two halves of one full-span run export through disjoint
transverse windows, even when the physical cross-section is large. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings



theorem TwoAxisCondition.exists_uniform_splitLongRunExport_four_p2mProof_8b67d75346d3
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
    ∀ gapFloor : ℕ, ∃ room depth laneWidth gap : ℕ,
    ∀ (B physical : HalfOpenLatticeBox 3) (period exit tangent : Fin 3), tangent ≠ exit →
      physical.IsNestedIn B →
      (∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j) →
      (∀ j, (room : ℤ) ≤ (physical.lower j - B.lower j) + (B.upper j - physical.upper j)) →
      ((M : ℕ) : ℤ) ∣ B.upper period - B.lower period →
      (∀ j, (physical.lower j = B.lower j ∨ (gap : ℤ) ≤ physical.lower j - B.lower j) ∧
        (physical.upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - physical.upper j)) →
      physical.upper exit + (depth : ℤ) ≤ B.upper exit →
      ∀ (guard : ℕ),
      ((2 * (2 * laneWidth + guard + 2 * depth) : ℕ) : ℤ) ≤
        (physical.lower tangent - B.lower tangent) + (B.upper tangent - physical.upper tangent) →
      ∀ (start : ℤ) (left right : ℕ), (M : ℕ) ∣ left → (M : ℕ) ∣ right →
      ∃ (L : LongRunExportAt P i B physical exit start left a K)
        (R : LongRunExportAt P i B physical exit (start + (left : ℤ)) right a K),
        (∀ p j, (L.port p).upper (i.succAbove j) - (L.port p).lower (i.succAbove j) ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p j, (R.port p).upper (i.succAbove j) - (R.port p).lower (i.succAbove j) ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p j, j ≠ exit → (gapFloor : ℤ) ≤ (L.port p).lower (i.succAbove j) - B.lower j ∧
          (gapFloor : ℤ) ≤ B.upper j - (L.port p).upper (i.succAbove j)) ∧
        (∀ p j, j ≠ exit → (gapFloor : ℤ) ≤ (R.port p).lower (i.succAbove j) - B.lower j ∧
          (gapFloor : ℤ) ≤ B.upper j - (R.port p).upper (i.succAbove j)) ∧
        (Pairwise fun p q => (L.port p).SeparatedBy (L.port q) (gapFloor : ℤ)) ∧
        (Pairwise fun p q => (R.port p).SeparatedBy (R.port q) (gapFloor : ℤ)) ∧
        (∀ p q j, j ≠ exit →
          (L.port p).upper (i.succAbove j) - (L.port q).lower (i.succAbove j) ≤ (room : ℤ)) ∧
        (∀ p q j, j ≠ exit →
          (R.port p).upper (i.succAbove j) - (R.port q).lower (i.succAbove j) ≤ (room : ℤ)) ∧
        ∀ l r, (L.port l).upper (i.succAbove tangent) + (guard : ℤ) ≤
          (R.port r).lower (i.succAbove tangent) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_filled_longHoleExport_four_withFloor_and_gap i
  refine ⟨D, hD, fun M hM hBig floor => ?_⟩
  obtain ⟨minimum, a, K, hMin, hMinFloor, hA, fill⟩ := fill M hM hBig floor
  refine ⟨minimum, a, K, hMin, hMinFloor, hA, fun gapFloor => ?_⟩
  obtain ⟨padding, gap, hFloorGap, fill⟩ := fill gapFloor (minimum + (M : ℕ))
  let depth := a * (M : ℕ) + gap
  let laneWidth := 2 * gap + K * (a * (M : ℕ) + (M : ℕ) + gap)
  let room := max padding (2 * (laneWidth + 2 * depth))
  have ha : 0 < a := hMin.trans_le hA
  refine ⟨room, depth, laneWidth, gap, ?_⟩
  intro B physical period exit tangent hT hNest hMinW hRoom hPeriod hMargins hDepth
    guard hTangent start left right hLP hRP
  obtain ⟨C⟩ := exists_singleHoleContraction B physical M minimum hMin hNest hMinW
  have hClo (j : Fin 3) : C.base.lower j ≤ C.hole.lower j := (C.nested j).1
  have hCwidth (j : Fin 3) : (room : ℤ) ≤ C.base.upper j - C.base.lower j := by
    have hl := C.lower_gap j
    have hu := C.upper_gap j
    have hw := (C.hole_width j).1
    have hr := hRoom j
    omega
  have hCPadding (j : Fin 3) : (padding : ℤ) ≤ C.base.upper j - C.base.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hCwidth j)
  have hCGap (j : Fin 3) :
      (C.hole.lower j = C.base.lower j ∨ (gap : ℤ) ≤ C.hole.lower j - C.base.lower j) ∧
      (C.hole.upper j = C.base.upper j ∨ (gap : ℤ) ≤ C.base.upper j - C.hole.upper j) := by
    obtain ⟨hl, hu⟩ := hMargins j
    exact ⟨hl.imp (fun h => by have e := C.lower_gap j; omega) (fun h => (C.lower_gap j).symm ▸ h),
      hu.imp (fun h => by have e := C.upper_gap j; omega) (fun h => (C.upper_gap j).symm ▸ h)⟩
  have hCPeriod : (M : ℤ) ∣ C.base.upper period - C.base.lower period := by
    have hEq : C.stretch period (C.base.upper period) - C.stretch period (C.base.lower period) =
        B.upper period - B.lower period := by
      change (stretchedLatticeBox C.stretch C.base).upper period -
          (stretchedLatticeBox C.stretch C.base).lower period = _
      rw [C.ambient_exact]
    have hm := (C.admissible period).interval_modEq (C.base.lower period) (C.base.upper period)
    rw [hEq] at hm
    exact Int.modEq_zero_iff_dvd.mp (hm.symm.trans (Int.modEq_zero_iff_dvd.mpr hPeriod))
  have hCEdge : C.hole.upper exit + (depth : ℤ) ≤ C.base.upper exit := by
    have hh := C.upper_gap exit
    omega
  have hCWindows (j : Fin 3) (_ : j ≠ exit) :
      2 * ((if j = tangent then 2 * (laneWidth : ℤ) + (guard : ℤ) else (laneWidth : ℤ)) +
        2 * (depth : ℤ)) ≤ (C.hole.lower j - C.base.lower j) + (C.base.upper j - C.hole.upper j) := by
    rw [C.lower_gap, C.upper_gap]
    by_cases hj : j = tangent
    · subst j
      simp only [if_pos rfl]
      push_cast at hTangent
      exact hTangent
    · simp only [if_neg hj]
      have hr := hRoom j
      have hl : ((2 * (laneWidth + 2 * depth) : ℕ) : ℤ) ≤ (room : ℤ) :=
        Int.ofNat_le.mpr (le_max_right _ _)
      push_cast at hl
      omega
  obtain ⟨cap, W, X, hWA, hXA, hWZ, hXZ, hFree, hWW, hXW, hWX⟩ :=
    C.base.exists_two_upperExitFrames_outside_contracted_hole C.hole exit tangent hT depth
      (laneWidth : ℤ) (guard : ℤ) (Int.natCast_nonneg _) (Int.natCast_nonneg _) C.nested hCEdge hCWindows
  let cells : Bool → HalfOpenLatticeBox 3 := fun b => if b then cap else C.base
  have one (F : OrientedFatFaceFrame cells depth false true) (hFA : F.frame.axis = exit)
      (hFZ : F.frame.level = C.base.upper exit)
      (hFW : ∀ j ≠ exit, (laneWidth : ℤ) = F.frame.box.upper j - F.frame.box.lower j)
      (hFree : ∀ j, F.frame.box.upper j ≤ C.hole.lower j ∨ C.hole.upper j ≤ F.frame.box.lower j)
      (t : ℤ) (length : ℕ) (hLen : (M : ℕ) ∣ length) :
      ∃ E : LongRunExportAt P i B physical exit t length a K,
        (∀ p j, (E.port p).upper (i.succAbove j) - (E.port p).lower (i.succAbove j) ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p j, j ≠ exit → (gapFloor : ℤ) ≤ (E.port p).lower (i.succAbove j) - B.lower j ∧
          (gapFloor : ℤ) ≤ B.upper j - (E.port p).upper (i.succAbove j)) ∧
        (Pairwise fun p q => (E.port p).SeparatedBy (E.port q) (gapFloor : ℤ)) ∧
        ∀ p j, C.stretch j (F.frame.box.lower j) ≤ (E.port p).lower (i.succAbove j) ∧
          (E.port p).upper (i.succAbove j) ≤ C.stretch j (F.frame.box.upper j) := by
    have hAvoid : Disjoint F.frame.box.finsetCells C.hole.finsetCells := by
      apply Finset.disjoint_left.mpr
      intro u hfu hhu
      have hl := (F.frame.box.mem_finsetCells_iff u).mp hfu exit
      have hh := (C.hole.mem_finsetCells_iff u).mp hhu exit
      rcases hFree exit with h | h <;> omega
    have hWidth (j : Fin 3) (hj : j ≠ F.frame.axis) : 2 * (gap : ℤ) +
          ((K * (a * (M : ℕ) + (M : ℕ) + gap) : ℕ) : ℤ) ≤ F.frame.box.upper j - F.frame.box.lower j := by
      rw [hFA] at hj
      have h := (hFW j hj).le
      dsimp only [laneWidth] at h
      push_cast at h ⊢
      exact h
    have hLower : F.frame.lowerCell = false := by
      rcases F.incident with h | h
      · exact h.1
      · have he := F.frame.upperFace
        rw [h.2, hFA, hFZ] at he
        change C.base.lower exit = C.base.upper exit at he
        have hw := (C.hole_width exit).1
        have hx := (C.nested exit).2.2
        have hl := hClo exit
        have hm := Int.natCast_pos.mpr hMin
        omega
    obtain ⟨T, _, hDis, hSub, hFill⟩ :=
      fill C.base cap C.hole period hCPadding hCPeriod C.nested
        (fun j => ⟨(C.hole_width j).1, (C.hole_width j).2.le⟩) hCGap F hAvoid hWidth t length hLen
    let V := F.trim (a * (M : ℕ)) gap (show a * (M : ℕ) + gap ≤ depth from le_rfl)
    obtain ⟨ports, hGeo, _, hWithin, hTight, hSep, hDisPorts, hDisSaved, hCov, hPositive⟩ :=
      T.stretch_inside_longRunExit i M ha hM C (show V.frame.lowerCell = false from hLower) exit
        (show V.frame.axis = exit from hFA) (show V.frame.level = C.base.upper exit from hFZ)
        t length hDis hSub hFill
    refine ⟨⟨T.count, T.count_le, ports, hGeo, hDisPorts, hDisSaved, hCov, hPositive⟩,
      fun p j => hTight p j (F.trim_outside_physical le_rfl C.hole hFree j),
      ?_, fun p q hpq => (hSep hpq).lower_gap (Int.ofNat_le.mpr hFloorGap), ?_⟩
    · intro p j hj
      have hm := C.stretchedPort_tangentWallMargin F hLower
        (d := a * (M : ℕ)) (gap := gap) le_rfl i (ports p) j (by rwa [hFA])
        (hWithin p j).1 (hWithin p j).2
      have hle : (gapFloor : ℤ) ≤ ((depth + gap : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (hFloorGap.trans (Nat.le_add_left _ _))
      exact ⟨hle.trans hm.1, hle.trans hm.2⟩
    intro p j
    obtain ⟨hl, hu⟩ := hWithin p j
    have hT := F.frame.trim_clearance (a * (M : ℕ)) gap (show a * (M : ℕ) + gap ≤ depth from le_rfl) j
    change F.frame.box.lower j + (gap : ℤ) ≤ V.frame.box.lower j ∧
      V.frame.box.upper j + (gap : ℤ) ≤ F.frame.box.upper j at hT
    have hBefore : F.frame.box.lower j ≤ V.frame.box.lower j :=
      le_trans (by have hz := Int.natCast_nonneg gap; omega) hT.1
    have hAfter : V.frame.box.upper j ≤ F.frame.box.upper j :=
      le_trans (by have hz := Int.natCast_nonneg gap; omega) hT.2
    exact ⟨((C.increasing j).monotone hBefore).trans hl,
      hu.trans ((C.increasing j).monotone hAfter)⟩
  obtain ⟨L, hLW, hLMargin, hLSep, hL⟩ := one W hWA hWZ hWW
    (fun j => (hFree j).imp And.left And.left) start left hLP
  obtain ⟨R, hRW, hRMargin, hRSep, hR⟩ := one X hXA hXZ hXW
    (fun j => (hFree j).imp And.right And.right) (start + (left : ℤ)) right hRP
  have spread (F : OrientedFatFaceFrame cells depth false true)
      (hWidth : ∀ j ≠ exit, (laneWidth : ℤ) = F.frame.box.upper j - F.frame.box.lower j)
      (hAway : ∀ j, F.frame.box.upper j ≤ C.hole.lower j ∨ C.hole.upper j ≤ F.frame.box.lower j)
      {t : ℤ} {length : ℕ} (E : LongRunExportAt P i B physical exit t length a K)
      (hIn : ∀ p j, C.stretch j (F.frame.box.lower j) ≤ (E.port p).lower (i.succAbove j) ∧
        (E.port p).upper (i.succAbove j) ≤ C.stretch j (F.frame.box.upper j)) :
      ∀ p q j, j ≠ exit → (E.port p).upper (i.succAbove j) - (E.port q).lower (i.succAbove j) ≤ (room : ℤ) := by
    intro p q j hj
    have h := hWidth j hj
    have hRoom' : laneWidth ≤ room := by dsimp only [room]; omega
    exact C.stretched_frame_difference j (by have hz := Int.natCast_nonneg laneWidth; omega)
      (hAway j) (h.symm.le.trans (Int.ofNat_le.mpr hRoom')) (hIn q j).1 (hIn p j).2
  refine ⟨L, R, hLW, hRW, hLMargin, hRMargin, hLSep, hRSep,
    spread W hWW (fun j => (hFree j).imp And.left And.left) L hL,
    spread X hXW (fun j => (hFree j).imp And.right And.right) R hR, fun l r => ?_⟩
  have hBand : W.frame.box.upper tangent ≤ X.frame.box.lower tangent := by
    have h := Int.natCast_nonneg guard
    omega
  have hb := intervalLength_le_of_strictMono _ (C.increasing tangent) hBand
  have hl := (hL l tangent).2
  have hr := (hR r tangent).1
  omega

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_splitLongRunExport_four_p2mProof_8b67d75346d3 := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_splitLongRunExport_four_p2mProof_8b67d75346d3
