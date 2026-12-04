-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_longHoleWrapper_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:14:53.646639+00:00
-- url     : https://prove2.me/submissions/cebed497-5ef3-41e9-b35a-0a2367655859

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Theorems.hex_f9.hex_e9.Thm_ContinuousRectangleTilings_exists_singleHoleContraction
import Theorems.hex_4b.hex_2a.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_filled_longHoleExport_four

/-!
# Admissible stretching and exact charge statements

Unit increments congruent to one preserve interval-length residues and
original-grid divisibility. This preserves original tileability and total
charge. Individual three-dimensional rectangle charges are periodic under
P. In dimension four only mixed two-axis corrections vanish in general;
the annulus argument does not identify a compressed fragment with its stretch.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators











/-- Every original-grid carrier stretches to a positive finite tiling by the
same original tile. Individual fragments need not keep their old charges. -/
theorem exists_stretchedGridTiling {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (φ : Fin d → ℤ → ℤ)
    (hφ : ∀ i, AdmissibleChargeMesh M (φ i)) (hmono : ∀ i, Monotone (φ i))
    (B : HalfOpenLatticeBox d) (hordered : ∀ i, B.lower i ≤ B.upper i)
    (hdvd : ∀ i, (R.val i : ℤ) ∣ B.upper i - B.lower i) :
    ∃ T : Finset (AnchoredBox P), (∀ C ∈ T, C.tile = R) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = (stretchedLatticeBox φ B).finsetCells := by
  apply exists_multipleGridTiling
  · intro i
    exact hmono i (hordered i)
  · intro i
    apply (hφ i).dvd_interval (R.val i : ℤ) (B.lower i) (B.upper i) _ (hdvd i)
    exact_mod_cast hM i









































end ContinuousRectangleTilings

end

/-! Allocate the actual shared export window at a prescribed upper face. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule

theorem HalfOpenLatticeBox.exists_upperExitFrame (B : HalfOpenLatticeBox 3) (axis : Fin 3) (D : ℕ)
    (hB : (D : ℤ) ≤ B.upper axis - B.lower axis) :
    ∃ cap : HalfOpenLatticeBox 3,
      ∃ W : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) D false true,
        W.frame.axis = axis ∧ W.frame.level = B.upper axis ∧
        W.frame.box.lower axis = B.upper axis - (D : ℤ) ∧
        (∀ j ≠ axis, W.frame.box.upper j - W.frame.box.lower j = B.upper j - B.lower j - 2 * (D : ℤ)) ∧
        cap.lower axis = B.upper axis ∧ cap.upper axis = B.upper axis + (D : ℤ) ∧
        (∀ j ≠ axis, cap.lower j = B.lower j ∧ cap.upper j = B.upper j) := by
  let cap := B.axisSlab axis (B.upper axis) (B.upper axis + (D : ℤ))
  let cell (b : Bool) := if b then cap else B
  have hCapLower : cap.lower axis = B.upper axis := by simp [cap, HalfOpenLatticeBox.axisSlab]
  have hCapUpper : cap.upper axis = B.upper axis + (D : ℤ) := by simp [cap, HalfOpenLatticeBox.axisSlab]
  have hCapSide (j : Fin 3) (hj : j ≠ axis) : cap.lower j = B.lower j ∧ cap.upper j = B.upper j := by
    simp [cap, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  let W : OrientedFatFaceFrame cell D false true :=
    ⟨FatFaceFrame.of_sharedFace (cell := cell) false true axis (B.upper axis) rfl hCapLower
      (by change B.lower axis ≤ B.upper axis - (D : ℤ); omega)
      hCapUpper.ge, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨cap, W, rfl, rfl, W.frame.boxLower, ?_, hCapLower, hCapUpper, hCapSide⟩
  intro j hj
  have hEnds := hCapSide j hj
  simp only [W, FatFaceFrame.of_sharedFace, if_neg hj, cell, Bool.false_eq_true, Bool.true_eq, if_false, if_true,
    hEnds.1, hEnds.2, max_self, min_self]
  omega

/-- The long physical hole stays on its original support, while its
positive export is centered on the literal upper cut of the wrapper. -/
theorem TwoAxisCondition.exists_filled_longHoleExport_at_upperFace_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D₀ ≤ (M : ℕ) → ∃ minimum a K : ℕ, 0 < minimum ∧ minimum ≤ a ∧
      ∀ bound : ℕ, ∃ room gap : ℕ,
      ∀ (B physical : HalfOpenLatticeBox 3) (periodAxis exitAxis : Fin 3),
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      ((M : ℕ) : ℤ) ∣ B.upper periodAxis - B.lower periodAxis →
      physical.IsNestedIn B →
      (∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j ∧
        physical.upper j - physical.lower j ≤ (bound : ℤ)) →
      (∀ j, (physical.lower j = B.lower j ∨ (gap : ℤ) ≤ physical.lower j - B.lower j) ∧
        (physical.upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - physical.upper j)) →
      physical.upper exitAxis + ((a * (M : ℕ) + gap : ℕ) : ℤ) ≤ B.upper exitAxis →
      ∀ (start : ℤ) (length : ℕ), (M : ℕ) ∣ length →
      ∃ (cap : HalfOpenLatticeBox 3)
        (W : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) (a * (M : ℕ) + gap) false true),
        W.frame.axis = exitAxis ∧ W.frame.level = B.upper exitAxis ∧
        let Q := ContinuousRectangleTilings.deleteAxisPalette P i
        ∃ T : DirectedFacePacket (K := K) Q (W.trim (a * (M : ℕ)) gap le_rfl)
            (finiteRegionCharge Q physical.finsetCells) gap,
          let inside := B.finsetCells ∩ T.region
          let whole := extrudedRegion i start length B.finsetCells
          let hole := extrudedRegion i start length physical.finsetCells
          let exported := extrudedRegion i start length inside
          FiniteRegionTiling P (extrudedRegion i start length T.region) ∧
          Disjoint hole exported ∧ (hole ∪ exported) ⊆ whole ∧
          FiniteRegionTiling P (whole \ (hole ∪ exported)) := by
  obtain ⟨D₀, hD₀, fill⟩ := hP.exists_filled_longHoleExport_four i
  refine ⟨D₀, hD₀, fun M hM hDM => ?_⟩
  obtain ⟨minimum, a, K, hMin, hMinA, fill⟩ := fill M hM hDM
  refine ⟨minimum, a, K, hMin, hMinA, fun bound => ?_⟩
  obtain ⟨room, gap, fill⟩ := fill bound
  let depth := a * (M : ℕ) + gap
  let slots := K * (a * (M : ℕ) + (M : ℕ) + gap)
  let wide := room + 2 * depth + 2 * gap + slots
  refine ⟨wide, gap, ?_⟩
  intro B physical time axis hWide hPeriod hNested hDepth hBoundary hClear start length hLength
  have hWideInt (j : Fin 3) : (room : ℤ) + 2 * (depth : ℤ) + 2 * (gap : ℤ) + slots ≤ B.upper j - B.lower j := by
    have h := hWide j
    change ((room + 2 * depth + 2 * gap + slots : ℕ) : ℤ) ≤ _ at h
    push_cast at h
    exact h
  obtain ⟨cap, W, hAxis, hLevel, hFace, hSides, _, _, _⟩ :=
    B.exists_upperExitFrame axis depth (by have h := hWideInt axis; omega)
  have hAvoid : Disjoint W.frame.box.finsetCells physical.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hl := ((W.frame.box.mem_finsetCells_iff u).mp hu axis).1
    have hh := ((physical.mem_finsetCells_iff u).mp hv axis).2
    change physical.upper axis + (depth : ℤ) ≤ B.upper axis at hClear
    omega
  refine ⟨cap, W, hAxis, hLevel, fill B cap physical time (fun j => by have h := hWideInt j; omega)
    hPeriod hNested hDepth hBoundary W hAvoid ?_ start length hLength⟩
  intro j hj
  rw [hAxis] at hj
  rw [hSides j hj]
  change 2 * (gap : ℤ) + (slots : ℤ) ≤ _
  have h := hWideInt j
  omega

end ContinuousRectangleTilings

end

/-! Stretch a finite tiled region together with every literal omitted box. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {d : ℕ}





private theorem stretchedUnit_unique {φ : Fin d → ℤ → ℤ} (hφ : ∀ j, StrictMono (φ j))
    {u v z : Site d} (hu : z ∈ (stretchedUnit φ u).finsetCells) (hv : z ∈ (stretchedUnit φ v).finsetCells) :
    u = v := by
  funext j
  have hu' := ((stretchedUnit φ u).mem_finsetCells_iff z).mp hu j
  have hv' := ((stretchedUnit φ v).mem_finsetCells_iff z).mp hv j
  change φ j (u j) ≤ z j ∧ z j < φ j (u j + 1) at hu'
  change φ j (v j) ≤ z j ∧ z j < φ j (v j + 1) at hv'
  rcases lt_trichotomy (u j) (v j) with h | h | h
  · have hm := (hφ j).monotone (show u j + 1 ≤ v j by omega)
    omega
  · exact h
  · have hm := (hφ j).monotone (show v j + 1 ≤ u j by omega)
    omega

theorem stretchFiniteRegion_box (φ : Fin d → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (B : HalfOpenLatticeBox d) :
    stretchFiniteRegion φ B.finsetCells = (stretchedLatticeBox φ B).finsetCells :=
  stretchedLatticeBox_gridPartition φ hφ B

theorem stretchFiniteRegion_mono (φ : Fin d → ℤ → ℤ) :
    Monotone (stretchFiniteRegion φ) := by
  intro U V h u hu
  obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp hu
  exact Finset.mem_biUnion.mpr ⟨v, h hv, hu⟩

theorem stretchFiniteRegion_biUnion {ι : Type*} (φ : Fin d → ℤ → ℤ)
    (I : Finset ι) (U : ι → Finset (Site d)) :
    stretchFiniteRegion φ (I.biUnion U) = I.biUnion (fun i => stretchFiniteRegion φ (U i)) := by
  ext u
  simp only [stretchFiniteRegion, Finset.mem_biUnion]
  exact ⟨fun ⟨v, ⟨i, hi, hv⟩, hu⟩ => ⟨i, hi, v, hv, hu⟩,
    fun ⟨i, hi, v, hv, hu⟩ => ⟨v, ⟨i, hi, hv⟩, hu⟩⟩

theorem stretchFiniteRegion_union (φ : Fin d → ℤ → ℤ) (U V : Finset (Site d)) :
    stretchFiniteRegion φ (U ∪ V) = stretchFiniteRegion φ U ∪ stretchFiniteRegion φ V := by
  ext u
  simp only [stretchFiniteRegion, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv | hv, hu⟩
    · exact Or.inl ⟨v, hv, hu⟩
    · exact Or.inr ⟨v, hv, hu⟩
  · rintro (⟨v, hv, hu⟩ | ⟨v, hv, hu⟩)
    · exact ⟨v, Or.inl hv, hu⟩
    · exact ⟨v, Or.inr hv, hu⟩

theorem stretchFiniteRegion_disjoint {φ : Fin d → ℤ → ℤ} (hφ : ∀ j, StrictMono (φ j))
    {U V : Finset (Site d)} (h : Disjoint U V) :
    Disjoint (stretchFiniteRegion φ U) (stretchFiniteRegion φ V) := by
  apply Finset.disjoint_left.mpr
  intro z hz ht
  obtain ⟨u, hu, hzu⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp ht
  have he := stretchedUnit_unique hφ hzu hzv
  exact Finset.disjoint_left.mp h hu (he.symm ▸ hv)

theorem stretchFiniteRegion_sdiff (φ : Fin d → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (U V : Finset (Site d)) :
    stretchFiniteRegion φ (U \ V) = stretchFiniteRegion φ U \ stretchFiniteRegion φ V := by
  ext u
  simp only [stretchFiniteRegion, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨v, ⟨hv, hn⟩, hu⟩
    refine ⟨⟨v, hv, hu⟩, ?_⟩
    rintro ⟨w, hw, hwu⟩
    exact hn ((stretchedUnit_unique hφ hu hwu).symm ▸ hw)
  · rintro ⟨⟨v, hv, hu⟩, hn⟩
    exact ⟨v, ⟨hv, fun hw => hn ⟨v, hw, hu⟩⟩, hu⟩



theorem FiniteRegionTiling.stretchFiniteRegion {P : Finset (Box d)} {U : Finset (Site d)}
    (h : FiniteRegionTiling P U) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (φ : Fin d → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (hPhase : ∀ j, AdmissibleChargeMesh M (φ j)) :
    FiniteRegionTiling P (ContinuousRectangleTilings.stretchFiniteRegion φ U) := by
  classical
  obtain ⟨T, hDisjoint, hCover⟩ := h
  rw [← hCover, stretchFiniteRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro a ha b hb hab
    exact stretchFiniteRegion_disjoint hφ (hDisjoint ha hb hab)
  · intro A _
    have hCells : A.latticeBounds.finsetCells = A.finsetCells := by
      ext u
      rw [HalfOpenLatticeBox.mem_finsetCells_iff, AnchoredBox.mem_finsetCells_iff, A.latticeBounds_cells]
    rw [← hCells, stretchFiniteRegion_box φ hφ]
    have hOrdered (j : Fin d) : A.latticeBounds.lower j ≤ A.latticeBounds.upper j := by
      change A.anchor j ≤ A.anchor j + (A.tile.val j : ℤ)
      exact le_add_of_nonneg_right (Int.natCast_nonneg _)
    have hDvd (j : Fin d) : (A.tile.val j : ℤ) ∣ A.latticeBounds.upper j - A.latticeBounds.lower j := by
      change (A.tile.val j : ℤ) ∣ A.anchor j + (A.tile.val j : ℤ) - A.anchor j
      simp
    obtain ⟨tiles, _, hd, hc⟩ := exists_stretchedGridTiling A.tile M (hM _ A.tile.property) φ hPhase
      (fun j => (hφ j).monotone) A.latticeBounds hOrdered hDvd
    exact ⟨tiles, hd, hc⟩

end ContinuousRectangleTilings

end

/-! Long-hole wrappers with clearance independent of the physical side bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

private theorem stretch_extrudedBox (i : Fin 4) (φ : Fin 3 → ℤ → ℤ)
    (start : ℤ) (length : ℕ) (B : HalfOpenLatticeBox 3) :
    stretchedLatticeBox (Fin.insertNth (α := fun _ : Fin 4 => ℤ → ℤ) i id φ)
      (extrudedBox i start length B) = extrudedBox i start length (stretchedLatticeBox φ B) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
  · subst j
    simp [stretchedLatticeBox, extrudedBox_normal_lower]
  · simp [stretchedLatticeBox, extrudedBox_transverse_lower]
  · subst j
    simp [stretchedLatticeBox, extrudedBox_normal_upper]
  · simp [stretchedLatticeBox, extrudedBox_transverse_upper]

private theorem interval_le_stretched (φ : ℤ → ℤ) (hφ : StrictMono φ) {a b : ℤ} (hab : a ≤ b) :
    b - a ≤ φ b - φ a := by
  apply Int.leInduction (m := a) (motive := fun u _ => u - a ≤ φ u - φ a) ?_ ?_ b hab
  · simp
  · intro u _ ih
    have h := hφ (show u < u + 1 by omega)
    omega

/-- The physical hole may have arbitrarily large sides in the
projected box. The width and clearance thresholds are fixed before
those sides are given. The original long coordinate is kept literal. -/
theorem TwoAxisCondition.exists_uniform_longHoleWrapper_four_p2mProof_b6b4f5cccd53 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum a K room gap : ℕ, 0 < minimum ∧ minimum ≤ a ∧
      ∀ (B physical : HalfOpenLatticeBox 3) (periodAxis exitAxis : Fin 3),
      physical.IsNestedIn B →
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
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint hole reserved ∧ hole ∪ reserved ⊆ full ∧
        FiniteRegionTiling P (full \ (hole ∪ reserved)) := by
  classical
  obtain ⟨D, hD, build⟩ := hP.exists_filled_longHoleExport_at_upperFace_four i
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, a, K, hMin, hA, build⟩ := build M hM hDM
  obtain ⟨room, gap, build⟩ := build (minimum + (M : ℕ))
  refine ⟨minimum, a, K, room, gap, hMin, hA, ?_⟩
  intro B physical periodAxis exitAxis hNest hMinWidth hRoom hPeriod hBoundary hClear start length hLen hL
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
  obtain ⟨cap, W, hAxis, hLevel, T, _, hDis, hSub, hFill⟩ :=
    build C.base C.hole periodAxis exitAxis hWide hPer C.nested
      (fun j => ⟨(C.hole_width j).1, (C.hole_width j).2.le⟩) hGap hEdge start length hL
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
  let fragments (j : Fin T.count) := clipBoxAtFace (T.boxes j) V.frame.axis V.frame.level false
  obtain ⟨hFrag, hWidth, hPair, _⟩ := T.literalFragments false
  change ((if V.frame.lowerCell then cap else C.base).finsetCells ∩ T.region =
    Finset.univ.biUnion (fun j => (fragments j).finsetCells)) at hFrag
  rw [show V.frame.lowerCell = false from hLowerOwner] at hFrag
  simp only [Bool.false_eq_true, if_false] at hFrag
  let φ := Fin.insertNth (α := fun _ : Fin 4 => ℤ → ℤ) i id C.stretch
  have hMono (j : Fin 4) : StrictMono (φ j) := by
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · subst j
      simpa only [φ, Fin.insertNth_apply_same] using (strictMono_id : StrictMono (id : ℤ → ℤ))
    · simpa only [φ, Fin.insertNth_apply_succAbove] using C.increasing k
  have hPhase (j : Fin 4) : AdmissibleChargeMesh (M : ℕ) (φ j) := by
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · subst j
      simp only [φ, Fin.insertNth_apply_same, AdmissibleChargeMesh, id_eq, add_sub_cancel_left, Int.ModEq.refl, implies_true]
    · simpa only [φ, Fin.insertNth_apply_succAbove] using C.admissible k
  let ports (j : Fin T.count) := extrudedBox i start length (stretchedLatticeBox C.stretch (fragments j))
  -- The compressed union stretches to the same number of literal output boxes.
  have hPorts : stretchFiniteRegion φ (extrudedRegion i start length (C.base.finsetCells ∩ T.region)) =
      Finset.univ.biUnion (fun j => (ports j).finsetCells) := by
    rw [hFrag, extrudedRegion_biUnion, stretchFiniteRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro j _
    rw [extrudedRegion_box, stretchFiniteRegion_box _ hMono, stretch_extrudedBox]
  have hWhole : stretchFiniteRegion φ (extrudedRegion i start length C.base.finsetCells) =
      extrudedRegion i start length B.finsetCells := by
    rw [extrudedRegion_box, stretchFiniteRegion_box _ hMono, stretch_extrudedBox, C.ambient_exact, extrudedRegion_box]
  have hHole : stretchFiniteRegion φ (extrudedRegion i start length C.hole.finsetCells) =
      extrudedRegion i start length physical.finsetCells := by
    rw [extrudedRegion_box, stretchFiniteRegion_box _ hMono, stretch_extrudedBox, C.physical_exact, extrudedRegion_box]
  refine ⟨T.count, ports, T.count_le, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨extrudedBox_normal_lower _ _ _ _, extrudedBox_normal_upper _ _ _ _, ?_, ?_⟩
    · have hp : (fragments p).upper exitAxis = C.base.upper exitAxis := by
        simp only [fragments, clipBoxAtFace, Bool.false_eq_true, if_false]
        rw [show V.frame.axis = exitAxis from hAxis, Function.update_self]
        exact hLevel
      change (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).upper
        (i.succAbove exitAxis) = B.upper exitAxis
      rw [extrudedBox_transverse_upper]
      change C.stretch exitAxis ((fragments p).upper exitAxis) = B.upper exitAxis
      rw [hp]
      change (stretchedLatticeBox C.stretch C.base).upper exitAxis = B.upper exitAxis
      rw [C.ambient_exact]
    · intro j hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      have hf : (a : ℤ) ≤ (fragments p).upper k - (fragments p).lower k := (hWidth p k).1
      have hw : (fragments p).lower k ≤ (fragments p).upper k := by omega
      change (a : ℤ) ≤ (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).upper
        (i.succAbove k) - (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).lower (i.succAbove k)
      rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
      exact hf.trans (interval_le_stretched _ (C.increasing k) hw)
  · intro p q hpq
    have h := stretchFiniteRegion_disjoint C.increasing (hPair hpq)
    rw [stretchFiniteRegion_box _ C.increasing, stretchFiniteRegion_box _ C.increasing] at h
    rw [show (ports p).finsetCells = _ from (extrudedRegion_box _ _ _ _).symm,
      show (ports q).finsetCells = _ from (extrudedRegion_box _ _ _ _).symm]
    exact extrudedRegion_disjoint _ _ _ h
  · rw [← hHole, ← hPorts]
    exact stretchFiniteRegion_disjoint hMono hDis
  · rw [← hHole, ← hPorts, ← stretchFiniteRegion_union, ← hWhole]
    exact stretchFiniteRegion_mono φ hSub
  · have h := hFill.stretchFiniteRegion (M : ℕ) hM φ hMono hPhase
    rw [stretchFiniteRegion_sdiff φ hMono, stretchFiniteRegion_union, hWhole, hHole, hPorts] at h
    exact h

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_longHoleWrapper_four_p2mProof_b6b4f5cccd53 := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_longHoleWrapper_four_p2mProof_b6b4f5cccd53
