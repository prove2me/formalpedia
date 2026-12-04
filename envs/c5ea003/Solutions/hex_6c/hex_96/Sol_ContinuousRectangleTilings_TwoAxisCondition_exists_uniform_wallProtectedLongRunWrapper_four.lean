-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_wallProtectedLongRunWrapper_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:35:18.530476+00:00
-- url     : https://prove2.me/submissions/5f8a966e-dff0-4f6d-9401-b2fc0f36710e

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

/-! Select the complete direct long-run wrapper with a quantitative wall margin. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_uniform_wallProtectedLongRunWrapper_four_p2mProof_82c8ac39cd5d {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∀ floor : ℕ, ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
      ∀ gapFloor : ℕ, ∃ room gap : ℕ, gapFloor ≤ gap ∧
      ∀ (A B physical : HalfOpenLatticeBox 3) (periodAxis exitAxis : Fin 3),
      B.IsNestedIn A → physical.IsNestedIn B →
      (∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j) →
      (∀ j, (room : ℤ) ≤ (physical.lower j - B.lower j) + (B.upper j - physical.upper j)) →
      ((M : ℕ) : ℤ) ∣ B.upper periodAxis - B.lower periodAxis →
      (∀ j, (physical.lower j = B.lower j ∨ (gap : ℤ) ≤ physical.lower j - B.lower j) ∧
        (physical.upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - physical.upper j)) →
      physical.upper exitAxis + ((a * (M : ℕ) + gap : ℕ) : ℤ) ≤ B.upper exitAxis →
      ∀ (start : ℤ) (length : ℕ), 0 < length → (M : ℕ) ∣ length →
      ∃ (r : ℕ) (ports : Fin r → HalfOpenLatticeBox 4),
        let hole := extrudedRegion i start length physical.finsetCells
        let full := extrudedRegion i start length B.finsetCells
        let reserved := (Finset.univ : Finset (Fin r)).biUnion (fun p => (ports p).finsetCells)
        r ≤ K ∧
        (∀ p, (ports p).lower i = start ∧ (ports p).upper i = start + (length : ℤ) ∧
          (ports p).upper (i.succAbove exitAxis) = B.upper exitAxis ∧
          ∀ j ≠ i, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
        (∀ p j, (ports p).upper (i.succAbove j) - (ports p).lower (i.succAbove j) ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p j, j ≠ exitAxis →
          ((a * (M : ℕ) + 2 * gap : ℕ) : ℤ) ≤ (ports p).lower (i.succAbove j) - A.lower j ∧
          ((a * (M : ℕ) + 2 * gap : ℕ) : ℤ) ≤ A.upper j - (ports p).upper (i.succAbove j)) ∧
        (Pairwise fun p q => (ports p).SeparatedBy (ports q) (gapFloor : ℤ)) ∧
        (∀ p q j, j ≠ exitAxis →
          (ports p).upper (i.succAbove j) - (ports q).lower (i.succAbove j) ≤ (room : ℤ)) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint hole reserved ∧ hole ∪ reserved ⊆ full ∧
        FiniteRegionTiling P (full \ (hole ∪ reserved)) := by
  classical
  obtain ⟨D, hD, build⟩ := hP.exists_filled_longHoleExport_four_withFloor_and_gap i
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨minimum, a, K, hMin, hFloor, hA, build⟩ := build M hM hDM floor
  refine ⟨minimum, a, K, hMin, hFloor, hA, fun gapFloor => ?_⟩
  obtain ⟨padding, gap, hFloorGap, build⟩ := build gapFloor (minimum + (M : ℕ))
  let depth := a * (M : ℕ) + gap
  let laneWidth := 2 * gap + K * (a * (M : ℕ) + (M : ℕ) + gap)
  let room := max padding (4 * laneWidth + 4 * depth)
  refine ⟨room, gap, hFloorGap, ?_⟩
  intro A B physical periodAxis exitAxis hBA hNest hMinWidth hRoom hPeriod hBoundary hClear start length hLen hL
  obtain ⟨C⟩ := exists_singleHoleContraction B physical M minimum hMin hNest hMinWidth
  have hWide (j : Fin 3) : (room : ℤ) ≤ C.base.upper j - C.base.lower j := by
    have h₁ := C.lower_gap j
    have h₂ := C.upper_gap j
    have h₃ := (C.hole_width j).1
    have h₄ := hRoom j
    omega
  have hGap (j : Fin 3) :
      (C.hole.lower j = C.base.lower j ∨ (gap : ℤ) ≤ C.hole.lower j - C.base.lower j) ∧
      (C.hole.upper j = C.base.upper j ∨ (gap : ℤ) ≤ C.base.upper j - C.hole.upper j) := by
    have h₁ := C.lower_gap j
    have h₂ := C.upper_gap j
    obtain ⟨h₃, h₄⟩ := hBoundary j
    exact ⟨h₃.imp (fun _ => by omega) (fun h => h₁.symm ▸ h),
      h₄.imp (fun _ => by omega) (fun h => h₂.symm ▸ h)⟩
  have hPer : (M : ℤ) ∣ C.base.upper periodAxis - C.base.lower periodAxis := by
    have hEq : C.stretch periodAxis (C.base.upper periodAxis) - C.stretch periodAxis (C.base.lower periodAxis) =
        B.upper periodAxis - B.lower periodAxis := by
      change (stretchedLatticeBox C.stretch C.base).upper periodAxis -
        (stretchedLatticeBox C.stretch C.base).lower periodAxis = _
      rw [C.ambient_exact]
    have h := (C.admissible periodAxis).interval_modEq (C.base.lower periodAxis) (C.base.upper periodAxis)
    rw [hEq] at h
    exact Int.modEq_zero_iff_dvd.mp (h.symm.trans (Int.modEq_zero_iff_dvd.mpr hPeriod))
  have hEdge : C.hole.upper exitAxis + ((a * (M : ℕ) + gap : ℕ) : ℤ) ≤ C.base.upper exitAxis := by
    have h := C.upper_gap exitAxis
    omega
  let tangent : Fin 3 := if exitAxis = 0 then 1 else 0
  have hTan : tangent ≠ exitAxis := by
    unfold tangent
    split <;> grind
  have hCSpaces (j : Fin 3) (_ : j ≠ exitAxis) :
      2 * ((if j = tangent then 2 * (laneWidth : ℤ) + 0 else (laneWidth : ℤ)) + 2 * (depth : ℤ)) ≤
        (C.hole.lower j - C.base.lower j) + (C.base.upper j - C.hole.upper j) := by
    have hSp : ((4 * laneWidth + 4 * depth : ℕ) : ℤ) ≤ (room : ℤ) :=
      Int.ofNat_le.mpr (le_max_right _ _)
    rw [C.lower_gap, C.upper_gap]
    have hh := hRoom j
    have hw := Int.natCast_nonneg laneWidth
    push_cast at hSp
    split <;> omega
  obtain ⟨cap, W, _, hAxis, _, hLevel, _, hFree, hShape, _, _⟩ :=
    C.base.exists_two_upperExitFrames_outside_contracted_hole C.hole exitAxis tangent hTan depth
      (laneWidth : ℤ) 0 (Int.natCast_nonneg _) le_rfl C.nested hEdge hCSpaces
  have hOff : ∀ j, W.frame.box.upper j ≤ C.hole.lower j ∨ C.hole.upper j ≤ W.frame.box.lower j :=
    fun j => (hFree j).imp And.left And.left
  have hAway : Disjoint W.frame.box.finsetCells C.hole.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hW := (W.frame.box.mem_finsetCells_iff u).mp hu exitAxis
    have hH := (C.hole.mem_finsetCells_iff u).mp hv exitAxis
    rcases hOff exitAxis with h | h <;> omega
  have hTangential : ∀ j, j ≠ W.frame.axis → 2 * (gap : ℤ) +
      ((K * (a * (M : ℕ) + (M : ℕ) + gap) : ℕ) : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j := by
    intro j hj
    rw [hAxis] at hj
    rw [← hShape j hj]
    simp only [laneWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, le_refl]
  have hBaseRoom (j : Fin 3) : (padding : ℤ) ≤ C.base.upper j - C.base.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hWide j)
  obtain ⟨T, _, hDis, hSub, hFill⟩ :=
    build C.base cap C.hole periodAxis hBaseRoom hPer C.nested
      (fun j => ⟨(C.hole_width j).1, (C.hole_width j).2.le⟩) hGap W hAway hTangential start length hL
  let V := W.trim (a * (M : ℕ)) gap le_rfl
  have hLowerOwner : W.frame.lowerCell = false := by
    rcases W.incident with h | h
    · exact h.1
    · have hh := W.frame.upperFace
      rw [h.2, hAxis, hLevel] at hh
      simp only [Bool.false_eq_true, if_false] at hh
      have h₁ := (C.hole_width exitAxis).1
      have h₂ := C.nested exitAxis
      have hm : (0 : ℤ) < minimum := by exact_mod_cast hMin
      omega
  obtain ⟨ports, hPorts, _, hTrimmed, hTight, hSep, hPair, hOld, hFit, hTile⟩ :=
    T.stretch_inside_longRunExit i M (hMin.trans_le hA) hM C hLowerOwner exitAxis
      (show V.frame.axis = exitAxis from hAxis) (show V.frame.level = C.base.upper exitAxis from hLevel)
      start length hDis hSub hFill
  refine ⟨T.count, ports, T.count_le, hPorts, ?_, ?_, ?_, ?_, hPair, hOld, hFit, hTile⟩
  · intro p j
    exact hTight p j (W.trim_outside_physical le_rfl C.hole hOff j)
  · intro p j hj
    have h := C.stretchedPort_tangentWallMargin W hLowerOwner le_rfl i (ports p) j
      (by rwa [hAxis]) (hTrimmed p j).1 (hTrimmed p j).2
    have hh := hBA j
    push_cast at h ⊢
    exact ⟨by have hl := h.1; omega, by have hu := h.2; omega⟩
  · intro p q hpq
    exact (hSep hpq).lower_gap (Int.ofNat_le.mpr hFloorGap)
  · intro p q j hj
    have hTrim := W.frame.trim_clearance (a * (M : ℕ)) gap le_rfl j
    have hP := C.trimmed_stretch_inside_frame j (Int.natCast_nonneg gap)
      hTrim.1 hTrim.2 (hTrimmed p j).1 (hTrimmed p j).2
    have hQ := C.trimmed_stretch_inside_frame j (Int.natCast_nonneg gap)
      hTrim.1 hTrim.2 (hTrimmed q j).1 (hTrimmed q j).2
    have hWidth := hShape j hj
    have hRoom' : laneWidth ≤ room := by
      dsimp only [room]
      omega
    have hRoom'' : (laneWidth : ℤ) ≤ room := Int.ofNat_le.mpr hRoom'
    have hOrder : W.frame.box.lower j ≤ W.frame.box.upper j := by
      have h := Int.natCast_nonneg laneWidth
      omega
    exact C.stretched_frame_difference j hOrder (hOff j) (hWidth.symm.le.trans hRoom'')
      (by have h := hQ.1; have hz := Int.natCast_nonneg gap; omega)
      (by have h := hP.2; have hz := Int.natCast_nonneg gap; omega)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_wallProtectedLongRunWrapper_four_p2mProof_82c8ac39cd5d := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_wallProtectedLongRunWrapper_four_p2mProof_82c8ac39cd5d
