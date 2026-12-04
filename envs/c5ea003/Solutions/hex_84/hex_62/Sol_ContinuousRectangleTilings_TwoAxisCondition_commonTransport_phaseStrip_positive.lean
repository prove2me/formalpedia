-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.commonTransport_phaseStrip_positive
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:27:30.720602+00:00
-- url     : https://prove2.me/submissions/fcc1c526-6c15-4b83-ae3c-8b3eacfe5818

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_a2.hex_ee.Def_RectangleTilingsGeometricFactors
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_d1.hex_79.Thm_ContinuousRectangleTilings_commonTransport_alignedStrip_positive

/-!
# Literal slice balance of distinct orientation streams

The transverse coefficients of each literal slice detect only the streams
normal to that slice. Other orientations vanish by the three-dimensional
single-axis annihilator. Arbitrary finite footprints and signed multiplicities
are permitted; no placement or disjointness assumption is needed for this
algebraic separation.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem projectedSliceChargeHom_transverse_coordinate (P : Finset (Box 4))
    (j : Fin 4) (k : Fin 3) :
    projectedSliceChargeHom P j (chargeCoordinate P (j.succAbove k) : RectangleChargeRing P) =
      AddMonoidAlgebra.singleZeroRingHom
        (chargeCoordinate (ContinuousRectangleTilings.deleteAxisPalette P j) k : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P j)) := by
  change projectedSliceLaurentHom P j (latticeMonomial (Pi.single (j.succAbove k) 1)) = _
  rw [← insertZeroSite_single, projectedSliceLaurentHom_monomial, insertZeroSite_apply_normal]
  have he : Fin.removeNth j (insertZeroSite j (Pi.single k 1)) = Pi.single k 1 := by
    funext l
    exact insertZeroSite_apply_transverse j (Pi.single k 1) l
  rw [he]
  rfl

theorem finiteRegionCharge_extruded_factor (P : Finset (Box 4)) (i : Fin 4)
    (a : ℤ) (L : ℕ) (hL : ∀ R ∈ P, (R i : ℕ) ∣ L) (F : Finset (Site 3)) :
    finiteRegionCharge P (extrudedRegion i a L F) =
      intervalFactorCharge (chargeCoordinate P i) a L *
        insertedLaurentCharge P i (∑ u ∈ F, latticeMonomial u) := by
  rw [← projectedExtrusionChargeMap_finiteRegion P i a L hL F]
  have hf : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) F =
      Ideal.Quotient.mk (rectangleChargeIdeal (ContinuousRectangleTilings.deleteAxisPalette P i))
        (∑ u ∈ F, latticeMonomial u) := by rw [finiteRegionCharge, map_sum]
  rw [hf, projectedExtrusionChargeMap_mk]

/-- A stream in another normal orientation disappears from the complete
Laurent-valued transverse-slice charge, before any height is selected. -/
theorem TwoAxisCondition.projectedSliceChargeHom_extruded_off_normal
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (i j : Fin 4) (hij : i ≠ j) (a : ℤ) (L : ℕ) (hML : M ∣ L)
    (F : Finset (Site 3)) :
    projectedSliceChargeHom P j (finiteRegionCharge P (extrudedRegion i a L F)) = 0 := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
  have hproj : ∀ R ∈ ContinuousRectangleTilings.deleteAxisPalette P j, ∀ l : Fin 3, (R l : ℕ) ∣ M := by
    intro R hR l
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact hM S hS (j.succAbove l)
  have hMzero := (hP.deleteAxisPalette j).singleAxisCharge_eq_zero k M hproj
  have hLzero : geometricFactor
      (chargeCoordinate (ContinuousRectangleTilings.deleteAxisPalette P j) k : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P j)) L = 0 := by
    obtain ⟨c, hc⟩ := geometricFactor_dvd_of_dvd
      (chargeCoordinate (ContinuousRectangleTilings.deleteAxisPalette P j) k : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P j)) hML
    rw [hc, hMzero, zero_mul]
  have hfactor : projectedSliceChargeHom P j
      (geometricFactor (chargeCoordinate P i : RectangleChargeRing P) L) = 0 := by
    rw [← hk, map_geometricFactor, projectedSliceChargeHom_transverse_coordinate,
      ← map_geometricFactor, hLzero, map_zero]
  rw [finiteRegionCharge_extruded_factor P i a L
    (fun R hR => (hM R hR i).trans hML), map_mul]
  unfold intervalFactorCharge
  rw [map_mul, hfactor, mul_zero, zero_mul]

/-- Every actual off-normal slice has zero projected charge, even when the
finite transverse footprint is arbitrarily clipped. -/
theorem TwoAxisCondition.projectedSlice_extruded_off_normal
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (i j : Fin 4) (hij : i ≠ j) (a z : ℤ) (L : ℕ) (hML : M ∣ L)
    (F : Finset (Site 3)) :
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j)
      (projectedRegionSlice j z (extrudedRegion i a L F)) = 0 := by
  rw [← projectedSliceChargeMap_finiteRegion]
  change projectedSliceChargeHom P j (finiteRegionCharge P (extrudedRegion i a L F)) z = 0
  rw [hP.projectedSliceChargeHom_extruded_off_normal M hM i j hij a L hML F]
  rfl

theorem projectedSliceChargeMap_extruded_same (P : Finset (Box 4))
    (i : Fin 4) (a z : ℤ) (L : ℕ) (F : Finset (Site 3)) :
    projectedSliceChargeMap P i z (finiteRegionCharge P (extrudedRegion i a L F)) =
      if a ≤ z ∧ z < a + (L : ℤ) then finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) F else 0 := by
  rw [projectedSliceChargeMap_finiteRegion]
  by_cases h : a ≤ z ∧ z < a + (L : ℤ)
  · rw [if_pos h]
    congr 1
    ext v
    exact (mem_projectedRegionSlice_extrudedRegion i a z L F v).trans (and_iff_right h)
  · rw [if_neg h]
    have hempty : projectedRegionSlice i z (extrudedRegion i a L F) = ∅ := by
      ext v
      simp only [mem_projectedRegionSlice_extrudedRegion, Finset.notMem_empty, iff_false,
        not_and]
      exact fun hz => (h hz).elim
    rw [hempty]
    simp [finiteRegionCharge]



/-- Whole-charge neutrality forces literal footprint neutrality separately
for every orientation and every height. Signed copies need not be disjoint. -/
theorem TwoAxisCondition.signed_streams_slice_balance {ι : Type*}
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (streams : Finset ι) (normal : ι → Fin 4) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3)) (coeff : ι → ℤ)
    (hlen : ∀ r ∈ streams, M ∣ len r)
    (hzero : (∑ r ∈ streams, coeff r •
      finiteRegionCharge P (extrudedRegion (normal r) (start r) (len r) (base r))) = 0)
    (j : Fin 4) (z : ℤ) :
    (∑ r ∈ activeNormalStreams streams normal start len j z,
      coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)) = 0 := by
  classical
  have h := congrArg (projectedSliceChargeMap P j z) hzero
  rw [map_sum, map_zero] at h
  rw [activeNormalStreams, Finset.sum_filter]
  calc
    _ = ∑ r ∈ streams, projectedSliceChargeMap P j z
        (coeff r • finiteRegionCharge P
          (extrudedRegion (normal r) (start r) (len r) (base r))) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [map_zsmul]
      by_cases hn : normal r = j
      · rw [hn, projectedSliceChargeMap_extruded_same]
        by_cases hz : start r ≤ z ∧ z < start r + (len r : ℤ)
        · simp [hz]
        · simp [hz]
      · have hz := hP.projectedSlice_extruded_off_normal M hM (normal r) j hn
          (start r) z (len r) (hlen r hr) (base r)
        rw [projectedSliceChargeMap_finiteRegion, hz]
        simp [hn]
    _ = 0 := h



/-- At every literal height the ending charge of one orientation equals
its starting charge. No bounds on a surrounding collector are needed. -/
theorem TwoAxisCondition.signed_streams_event_balance {ι : Type*}
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (streams : Finset ι) (normal : ι → Fin 4) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3)) (coeff : ι → ℤ)
    (hlen : ∀ r ∈ streams, M ∣ len r)
    (hzero : (∑ r ∈ streams, coeff r •
      finiteRegionCharge P (extrudedRegion (normal r) (start r) (len r) (base r))) = 0)
    (j : Fin 4) (z : ℤ) :
    (∑ r ∈ streams.filter (fun r => normal r = j ∧ start r + (len r : ℤ) = z ∧ 0 < len r),
      coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)) =
    (∑ r ∈ streams.filter (fun r => normal r = j ∧ start r = z ∧ 0 < len r),
      coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)) := by
  classical
  let before := activeNormalStreams streams normal start len j (z - 1)
  let after := activeNormalStreams streams normal start len j z
  let common := before ∩ after
  let f r := coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)
  have hb : (∑ r ∈ before, f r) = 0 :=
    hP.signed_streams_slice_balance M hM streams normal start len base coeff hlen hzero j (z - 1)
  have ha : (∑ r ∈ after, f r) = 0 :=
    hP.signed_streams_slice_balance M hM streams normal start len base coeff hlen hzero j z
  have hcutB : before \ common = streams.filter
      (fun r => normal r = j ∧ start r + (len r : ℤ) = z ∧ 0 < len r) := by
    ext r
    simp only [before, after, common, activeNormalStreams, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_sdiff]
    by_cases hr : r ∈ streams <;> by_cases hn : normal r = j
    · simp only [hr, hn, true_and]
      omega
    · simp [hn]
    · simp [hr]
    · simp [hr]
  have hcutA : after \ common = streams.filter
      (fun r => normal r = j ∧ start r = z ∧ 0 < len r) := by
    ext r
    simp only [before, after, common, activeNormalStreams, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_sdiff]
    by_cases hr : r ∈ streams <;> by_cases hn : normal r = j
    · simp only [hr, hn, true_and]
      omega
    · simp [hn]
    · simp [hr]
    · simp [hr]
  rw [← hcutB, ← hcutA]
  change (∑ r ∈ before \ common, f r) = ∑ r ∈ after \ common, f r
  apply add_right_cancel (b := ∑ r ∈ common, f r)
  rw [Finset.sum_sdiff Finset.inter_subset_left, Finset.sum_sdiff Finset.inter_subset_right, hb, ha]

end ContinuousRectangleTilings

end

/-! Literal phase padding for the normal supports of processor blocks. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



private theorem phase_le_step_of_lt (M : ℕ) (hM : 0 < M) {a b : ℤ}
    (h : a ≡ b [ZMOD (M : ℤ)]) (hlt : a < b) : a + (M : ℤ) ≤ b := by
  have hd : (M : ℤ) ∣ b - a := Int.modEq_iff_dvd.mp h
  have hx : 0 < b - a := sub_pos.mpr hlt
  have hh := Int.le_of_dvd hx hd
  have hm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  omega

/-- A one-period block either avoids a same-phase obstacle support,
or its whole normal interval lies in that literal support. -/
theorem phaseBlock_inside_or_disjoint (M : ℕ) (hM : 0 < M) (phase a b z : ℤ)
    (ha : a ≡ phase [ZMOD (M : ℤ)]) (hb : b ≡ phase [ZMOD (M : ℤ)])
    (hz : z ≡ phase [ZMOD (M : ℤ)]) :
    z + (M : ℤ) ≤ a ∨ b ≤ z ∨ (a ≤ z ∧ z + (M : ℤ) ≤ b) := by
  rcases le_or_gt b z with h | h
  · exact Or.inr (Or.inl h)
  rcases le_or_gt a z with hl | hl
  · exact Or.inr (Or.inr ⟨hl, phase_le_step_of_lt M hM (hz.trans hb.symm) h⟩)
  · exact Or.inl (phase_le_step_of_lt M hM (hz.trans ha.symm) hl)



theorem extrudedRegion_periodBlocks (i : Fin 4) (start : ℤ) (M n : ℕ) (F : Finset (Site 3)) :
    (Finset.range n).biUnion (fun k => extrudedRegion i (start + ((k * M : ℕ) : ℤ)) M F) =
      extrudedRegion i start (n * M) F := by
  induction n with
  | zero =>
    ext u
    simp [mem_extrudedRegion]
    omega
  | succ n ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, Finset.union_comm]
    exact (extrudedRegion_append i F start (n * M) M).2.trans (by
      rw [Nat.succ_mul])



end ContinuousRectangleTilings

end

/-! Exact charge balance for each direction and normal start phase. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

private theorem intervalWeight_eq_zero_of_balanced_events {ι A : Type*} [AddCommGroup A]
    (I : Finset ι) (lo : ι → ℤ) (len : ι → ℕ) (weight : ι → A)
    (hEvent : ∀ z : ℤ,
      (∑ r ∈ I.filter (fun r => lo r + (len r : ℤ) = z ∧ 0 < len r), weight r) =
      (∑ r ∈ I.filter (fun r => lo r = z ∧ 0 < len r), weight r)) (z : ℤ) :
    (∑ r ∈ I.filter (fun r => lo r ≤ z ∧ z < lo r + (len r : ℤ)), weight r) = 0 := by
  classical
  let active (t : ℤ) := I.filter fun r => lo r ≤ t ∧ t < lo r + (len r : ℤ)
  let levels := insert z (I.image lo)
  have hLevels : levels.Nonempty := ⟨z, Finset.mem_insert_self _ _⟩
  let low := levels.min' hLevels - 1
  have hLow : low ≤ z := by
    have hh := levels.min'_le z (Finset.mem_insert_self _ _)
    dsimp only [low]
    omega
  have hEmpty : active low = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨h₁, h₂, _⟩ := Finset.mem_filter.mp hr
    have hh := levels.min'_le (lo r) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lo h₁))
    dsimp only [low] at h₂
    omega
  have hStep (t : ℤ) : (∑ r ∈ active (t + 1), weight r) = ∑ r ∈ active t, weight r := by
    let common := active t ∩ active (t + 1)
    have hOld : active t \ common = I.filter (fun r => lo r + (len r : ℤ) = t + 1 ∧ 0 < len r) := by
      ext r
      simp only [active, common, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hr : r ∈ I
      · simp only [hr, true_and]
        omega
      · simp [hr]
    have hNew : active (t + 1) \ common = I.filter (fun r => lo r = t + 1 ∧ 0 < len r) := by
      ext r
      simp only [active, common, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hr : r ∈ I
      · simp only [hr, true_and]
        omega
      · simp [hr]
    have hEq := hEvent (t + 1)
    rw [← hOld, ← hNew] at hEq
    have hBefore : (∑ r ∈ active t \ common, weight r) + (∑ r ∈ common, weight r) =
        ∑ r ∈ active t, weight r := Finset.sum_sdiff Finset.inter_subset_left
    have hAfter : (∑ r ∈ active (t + 1) \ common, weight r) + (∑ r ∈ common, weight r) =
        ∑ r ∈ active (t + 1), weight r := Finset.sum_sdiff Finset.inter_subset_right
    exact hAfter.symm.trans ((congrArg (fun x => x + ∑ r ∈ common, weight r) hEq.symm).trans hBefore)
  have hAll (k : ℕ) : (∑ r ∈ active (low + (k : ℤ)), weight r) = 0 := by
    induction k with
    | zero => simp [hEmpty]
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, hStep]
      exact ih
  have hz : low + (((z - low).toNat : ℕ) : ℤ) = z := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hLow)]
    omega
  simpa only [hz] using hAll ((z - low).toNat)

/-- Period-divisible stream lengths prevent two different phase classes
from exchanging charge. Each phase class is neutral at every slice. -/
theorem TwoAxisCondition.signed_streams_phase_interval_balance {ι : Type*}
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (streams : Finset ι) (normal : ι → Fin 4) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3)) (coeff : ι → ℤ) (hlen : ∀ r ∈ streams, M ∣ len r)
    (hzero : (∑ r ∈ streams, coeff r •
      finiteRegionCharge P (extrudedRegion (normal r) (start r) (len r) (base r))) = 0)
    (j : Fin 4) (phase z : ℤ) :
    let phaseStreams := streams.filter fun r => normal r = j ∧ start r ≡ phase [ZMOD (M : ℤ)]
    (∑ r ∈ phaseStreams.filter (fun r => start r ≤ z ∧ z < start r + (len r : ℤ)),
      coeff r • finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r)) = 0 := by
  intro phaseStreams
  apply intervalWeight_eq_zero_of_balanced_events
  intro t
  have hLenPhase (r : ι) (hr : r ∈ streams) : start r + (len r : ℤ) ≡ start r [ZMOD (M : ℤ)] := by
    have hd : (M : ℤ) ∣ (len r : ℤ) := by exact_mod_cast hlen r hr
    simpa only [add_zero] using (Int.ModEq.refl (start r)).add (Int.modEq_zero_iff_dvd.mpr hd)
  have hSrc (r : ι) (hr : r ∈ streams) (he : start r + (len r : ℤ) = t) :
      (start r ≡ phase [ZMOD (M : ℤ)]) ↔ (t ≡ phase [ZMOD (M : ℤ)]) := by
    rw [← he]
    exact ⟨fun h => (hLenPhase r hr).trans h, fun h => (hLenPhase r hr).symm.trans h⟩
  by_cases ht : t ≡ phase [ZMOD (M : ℤ)]
  · have hOld : phaseStreams.filter (fun r => start r + (len r : ℤ) = t ∧ 0 < len r) =
        streams.filter (fun r => normal r = j ∧ start r + (len r : ℤ) = t ∧ 0 < len r) := by
      ext r
      simp only [phaseStreams, Finset.mem_filter]
      exact ⟨fun ⟨⟨hr, hn, _⟩, he, hp⟩ => ⟨hr, hn, he, hp⟩,
        fun ⟨hr, hn, he, hp⟩ => ⟨⟨hr, hn, (hSrc r hr he).mpr ht⟩, he, hp⟩⟩
    have hNew : phaseStreams.filter (fun r => start r = t ∧ 0 < len r) =
        streams.filter (fun r => normal r = j ∧ start r = t ∧ 0 < len r) := by
      ext r
      simp only [phaseStreams, Finset.mem_filter]
      exact ⟨fun ⟨⟨hr, hn, _⟩, he, hp⟩ => ⟨hr, hn, he, hp⟩,
        fun ⟨hr, hn, he, hp⟩ => ⟨⟨hr, hn, he.symm ▸ ht⟩, he, hp⟩⟩
    rw [hOld, hNew]
    exact hP.signed_streams_event_balance M hM streams normal start len base coeff hlen hzero j t
  · have hOld : phaseStreams.filter (fun r => start r + (len r : ℤ) = t ∧ 0 < len r) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      simp only [phaseStreams, Finset.mem_filter] at hr
      exact ht ((hSrc r hr.1.1 hr.2.1).mp hr.1.2.2)
    have hNew : phaseStreams.filter (fun r => start r = t ∧ 0 < len r) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      simp only [phaseStreams, Finset.mem_filter] at hr
      exact ht (hr.2.1 ▸ hr.1.2.2)
    rw [hOld, hNew]

/-- The actual disjoint footprint union in a single normal direction and
start phase has zero projected charge on every literal slice. -/
theorem TwoAxisCondition.disjoint_streams_phase_union_charge_zero {ι : Type*}
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (I : Finset ι) (normal : ι → Fin 4) (start : ι → ℤ) (len : ι → ℕ)
    (base : ι → Finset (Site 3)) (hlen : ∀ r ∈ I, M ∣ len r)
    (hdisj : (I : Set ι).PairwiseDisjoint
      (fun r => extrudedRegion (normal r) (start r) (len r) (base r)))
    (hzero : finiteRegionCharge P
      (I.biUnion (fun r => extrudedRegion (normal r) (start r) (len r) (base r))) = 0)
    (j : Fin 4) (phase z : ℤ) :
    let selected := (I.filter fun r => normal r = j ∧ start r ≡ phase [ZMOD (M : ℤ)]).filter
      (fun r => start r ≤ z ∧ z < start r + (len r : ℤ))
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (selected.biUnion base) = 0 := by
  intro selected
  have hSum : (∑ r ∈ I, finiteRegionCharge P (extrudedRegion (normal r) (start r) (len r) (base r))) = 0 := by
    rw [← hzero]
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hdisj]
  have hWeight := hP.signed_streams_phase_interval_balance M hM I normal start len base
    (fun _ => (1 : ℤ)) hlen (by simpa only [one_zsmul] using hSum) j phase z
  have hSelected (r : ι) (hr : r ∈ selected) : r ∈ I ∧ normal r = j ∧
      start r ≤ z ∧ z < start r + (len r : ℤ) := by
    have h := Finset.mem_filter.mp hr
    have h' := Finset.mem_filter.mp h.1
    exact ⟨h'.1, h'.2.1, h.2⟩
  have hProj : (selected : Set ι).PairwiseDisjoint base := by
    intro r hr s hs hrs
    obtain ⟨hrI, hrj, hrlo, hrhi⟩ := hSelected r hr
    obtain ⟨hsI, hsj, hslo, hshi⟩ := hSelected s hs
    apply Finset.disjoint_left.mpr
    intro v hv hw
    let u : Site 4 := Fin.insertNth j z v
    have huR : u ∈ extrudedRegion (normal r) (start r) (len r) (base r) := by
      rw [hrj, mem_extrudedRegion]
      simpa only [u, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using And.intro hrlo ⟨hrhi, hv⟩
    have huS : u ∈ extrudedRegion (normal s) (start s) (len s) (base s) := by
      rw [hsj, mem_extrudedRegion]
      simpa only [u, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using And.intro hslo ⟨hshi, hw⟩
    exact Finset.disjoint_left.mp (hdisj hrI hsI hrs) huR huS
  have hCombine : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (selected.biUnion base) =
      ∑ r ∈ selected, finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j) (base r) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hProj
  rw [hCombine]
  simpa only [one_zsmul] using hWeight

end ContinuousRectangleTilings

end

/-! Resolve an entire literal phase class of a protected transport strip. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

/-- Positive local fills for the neutral projected complements close the
entire phase class on its actual channel supports. All other protected
carriers are kept in their original places. -/
theorem TwoAxisCondition.commonTransport_phaseStrip_positive_p2mProof_c0dd9d2307a0 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) {κ ι : Type*} (i : Fin 4) (M n : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (start : ℤ) (F : Finset (Site 3))
    (I : Finset ι) (lower : ι → ℤ) (width : ι → ℕ) (base : ι → Finset (Site 3))
    (hLo : ∀ t ∈ I, lower t ≡ start [ZMOD (M : ℤ)])
    (hHi : ∀ t ∈ I, lower t + (width t : ℤ) ≡ start [ZMOD (M : ℤ)])
    (S : Finset κ) (normal : κ → Fin 4) (lo : κ → ℤ) (len : κ → ℕ) (foot : κ → Finset (Site 3))
    (hLen : ∀ t ∈ S, M ∣ len t)
    (hSep : (S : Set κ).PairwiseDisjoint (fun t => extrudedRegion (normal t) (lo t) (len t) (foot t)))
    (hZero : finiteRegionCharge P (S.biUnion (fun t => extrudedRegion (normal t) (lo t) (len t) (foot t))) = 0) :
    let Q := ContinuousRectangleTilings.deleteAxisPalette P i
    let z (k : ℕ) := start + ((k * M : ℕ) : ℤ)
    let active (k : ℕ) := I.filter fun t => lower t ≤ z k ∧ z k + (M : ℤ) ≤ lower t + (width t : ℤ)
    let phase := S.filter fun t => normal t = i ∧ lo t ≡ start [ZMOD (M : ℤ)]
    let ports (k : ℕ) := (phase.filter (fun t => lo t ≤ z k ∧ z k < lo t + (len t : ℤ))).biUnion foot
    let domain (k : ℕ) := F \ (active k).biUnion base
    let carrier := I.biUnion fun t => extrudedRegion i (lower t) (width t) (base t)
    let target := phase.biUnion fun t => extrudedRegion i (lo t) (len t) (foot t)
    (∀ k < n, ports k ⊆ domain k) → (∀ k < n, finiteRegionCharge Q (domain k) = 0) →
    (∀ k < n, finiteRegionCharge Q (domain k \ ports k) = 0 →
      FiniteRegionTiling Q (domain k \ ports k)) →
    FiniteRegionTiling P (extrudedRegion i start (n * M) F \ (carrier ∪ target)) := by
  classical
  intro Q z active phase ports domain carrier target hInside hDomain hFill
  have hNeutral (k : ℕ) : finiteRegionCharge Q (ports k) = 0 :=
    hP.disjoint_streams_phase_union_charge_zero M hM S normal lo len foot hLen hSep hZero i start (z k)
  have hF (k : ℕ) (hk : k < n) : FiniteRegionTiling Q (F \ ((active k).biUnion base ∪ ports k)) := by
    have hEq : F \ ((active k).biUnion base ∪ ports k) = domain k \ ports k := by
      ext v
      simp only [domain, Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [hEq]
    apply hFill k hk
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ (hInside k hk), hDomain k hk, hNeutral k, sub_zero]
  have hPositive := commonTransport_alignedStrip_positive i M n hMpos (fun R hR => hM R hR i)
    start F I lower width base hLo hHi ports hF
  let staged := (Finset.range n).biUnion fun k => extrudedRegion i (z k) M (ports k)
  have hZ (k : ℕ) : z k ≡ start [ZMOD (M : ℤ)] := by
    have hd : (M : ℤ) ∣ ((k * M : ℕ) : ℤ) := by exact_mod_cast dvd_mul_left M k
    simpa only [z, add_zero] using (Int.ModEq.refl start).add (Int.modEq_zero_iff_dvd.mpr hd)
  have hBlock (k : ℕ) {u : Site 4} (hLow : z k ≤ u i) (hHigh : u i < z k + (M : ℤ)) :
      u ∈ target ↔ i.removeNth u ∈ ports k := by
    constructor
    · intro hu
      obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
      have hp := Finset.mem_filter.mp ht
      have hd : (M : ℤ) ∣ (len t : ℤ) := by exact_mod_cast hLen t hp.1
      have hh : lo t + (len t : ℤ) ≡ start [ZMOD (M : ℤ)] := by
        simpa only [add_zero] using hp.2.2.add (Int.modEq_zero_iff_dvd.mpr hd)
      obtain ⟨hlo, hhi, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      rcases phaseBlock_inside_or_disjoint M hMpos start (lo t) (lo t + (len t : ℤ)) (z k) hp.2.2 hh (hZ k)
        with hn | hn | ⟨hl, hr⟩
      · omega
      · omega
      · exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hl, by omega⟩, hb⟩
    · intro hu
      obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hp, hlo, hhi⟩ := Finset.mem_filter.mp ht
      have htS := Finset.mem_filter.mp hp
      have hd : (M : ℤ) ∣ (len t : ℤ) := by exact_mod_cast hLen t htS.1
      have he : lo t + (len t : ℤ) ≡ start [ZMOD (M : ℤ)] := by
        simpa only [add_zero] using htS.2.2.add (Int.modEq_zero_iff_dvd.mpr hd)
      have hUpper := phaseBlock_inside_or_disjoint M hMpos start (lo t) (lo t + (len t : ℤ)) (z k)
        htS.2.2 he (hZ k)
      refine Finset.mem_biUnion.mpr ⟨t, hp, (mem_extrudedRegion _ _ _ _ _).mpr ⟨by omega, ?_, hv⟩⟩
      rcases hUpper with hn | hn | hn <;> omega
  have hAt (u : Site 4) (hu : u ∈ extrudedRegion i start (n * M) F) : u ∈ staged ↔ u ∈ target := by
    constructor
    · intro hs
      obtain ⟨k, _, hp⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨hl, hh, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hp
      exact (hBlock k hl hh).mpr hb
    · intro ht
      rw [← extrudedRegion_periodBlocks i start M n F] at hu
      obtain ⟨k, hk, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hl, hh, _⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      exact Finset.mem_biUnion.mpr ⟨k, hk,
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, (hBlock k hl hh).mp ht⟩⟩
  have hEq : extrudedRegion i start (n * M) F \ (carrier ∪ staged) =
      extrudedRegion i start (n * M) F \ (carrier ∪ target) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    by_cases h : u ∈ extrudedRegion i start (n * M) F
    · simp only [h, true_and, hAt u h]
    · simp only [h, false_and]
  rw [← hEq]
  exact hPositive

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.commonTransport_phaseStrip_positive_p2mProof_c0dd9d2307a0 := @ContinuousRectangleTilings.TwoAxisCondition.commonTransport_phaseStrip_positive_p2mProof_c0dd9d2307a0
