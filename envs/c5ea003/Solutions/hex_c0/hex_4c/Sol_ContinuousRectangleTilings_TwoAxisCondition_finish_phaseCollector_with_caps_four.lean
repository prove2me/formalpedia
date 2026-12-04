-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.finish_phaseCollector_with_caps_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:14:31.768223+00:00
-- url     : https://prove2.me/submissions/41f46957-4bd1-4c04-bcfa-3b6231515210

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-! Positively export a non-transport long hole on its literal support. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem extrudedRegion_sdiff_set (i : Fin 4) (start : ℤ) (length : ℕ) (S T : Finset (Site 3)) :
    extrudedRegion i start length (S \ T) =
      extrudedRegion i start length S \ extrudedRegion i start length T := by
  ext u
  simp only [mem_extrudedRegion, Finset.mem_sdiff]
  tauto



end ContinuousRectangleTilings

end

/-! Exact projected charge of a wrapper containing both processor caps. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



theorem phaseCaps_partition (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ)
    (hL : B.lower i ≤ lo) (hM : lo ≤ hi) (hU : hi ≤ B.upper i) :
    let C := (B.axisSlab i lo hi).finsetCells
    Disjoint (phaseCapCells B i lo hi) C ∧ phaseCapCells B i lo hi ∪ C = B.finsetCells := by
  intro C
  have hLeft := B.axisSlab_finsetCells_disjoint i (B.lower i) lo hi
  have hRight := (B.axisSlab_finsetCells_disjoint i lo hi (B.upper i)).symm
  constructor
  · exact Finset.disjoint_union_left.mpr ⟨hLeft, hRight⟩
  · unfold phaseCapCells
    rw [Finset.union_right_comm]
    change ((B.axisSlab i (B.lower i) lo).finsetCells ∪ (B.axisSlab i lo hi).finsetCells) ∪
      (B.axisSlab i hi (B.upper i)).finsetCells = B.finsetCells
    rw [B.axisSlab_finsetCells_split i (B.lower i) lo hi hL hM,
      B.axisSlab_finsetCells_split i (B.lower i) hi (B.upper i) (hL.trans hM) hU,
      HalfOpenLatticeBox.axisSlab_eq_self]

/-- A period-long middle contributes zero projected charge. The whole
charge of an arbitrary-residue base therefore belongs to its two caps. -/
theorem TwoAxisCondition.phaseCaps_charge_eq_base_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ) (hB : ∀ j, B.lower j ≤ B.upper j)
    (hL : B.lower i ≤ lo) (hMid : lo ≤ hi) (hU : hi ≤ B.upper i)
    (hPeriod : (M : ℤ) ∣ hi - lo) :
    finiteRegionCharge Q (phaseCapCells B i lo hi) = finiteRegionCharge Q B.finsetCells := by
  let C := B.axisSlab i lo hi
  have hMidOrder (j : Fin 3) : C.lower j ≤ C.upper j := by
    by_cases hj : j = i
    · subst j
      simpa [C, HalfOpenLatticeBox.axisSlab] using hMid
    · simpa [C, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hB j
  have hDvd : (M : ℤ) ∣ C.upper i - C.lower i := by simpa [C, HalfOpenLatticeBox.axisSlab] using hPeriod
  have hZero := hQ.finiteRegionCharge_periodicSide_three M hM C hMidOrder i hDvd
  obtain ⟨hDis, hUnion⟩ := phaseCaps_partition B i lo hi hL hMid hU
  rw [← hUnion, finiteRegionCharge_union _ _ _ hDis, hZero, add_zero]

/-- Cap charge and physical charge cancel even when the physical footprint
union is charged. The original physical holes are removed as whole sets.
Any part of a straight carrier in a cap is neutral by its transverse period. -/
theorem TwoAxisCondition.phaseCapWrapper_residual_charge_zero_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (i : Fin 3) (lo hi : ℤ) (hB : ∀ j, B.lower j ≤ B.upper j)
    (hL : B.lower i ≤ lo) (hMid : lo ≤ hi) (hU : hi ≤ B.upper i)
    (hPeriod : (M : ℤ) ∣ hi - lo)
    (middle physical foreign : Finset (Site 3))
    (hMiddle : middle ⊆ (B.axisSlab i lo hi).finsetCells)
    (hMiddleZero : finiteRegionCharge Q middle = 0)
    (hPhysical : physical ⊆ B.finsetCells)
    (hPhysicalZero : finiteRegionCharge Q (B.finsetCells \ physical) = 0)
    (hReserve : physical ∪ foreign ⊆ phaseCapCells B i lo hi ∪ middle)
    (hForeign : Disjoint physical foreign)
    (hForeignZero : finiteRegionCharge Q foreign = 0) :
    finiteRegionCharge Q ((phaseCapCells B i lo hi ∪ middle) \ (physical ∪ foreign)) = 0 := by
  have hCap := hQ.phaseCaps_charge_eq_base_three M hM B i lo hi hB hL hMid hU hPeriod
  have hDis := (phaseCaps_partition B i lo hi hL hMid hU).1.mono_right hMiddle
  have hH : finiteRegionCharge Q B.finsetCells = finiteRegionCharge Q physical := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hPhysical] at hPhysicalZero
    exact sub_eq_zero.mp hPhysicalZero
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hReserve,
    finiteRegionCharge_union _ _ _ hDis, finiteRegionCharge_union _ _ _ hForeign, hMiddleZero, hForeignZero,
    add_zero, add_zero, hCap, hH, sub_self]

end ContinuousRectangleTilings

end

/-! Restore the full physical wrapper and the padding of waiting streams. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



/-- Put the entire cap-and-room wrapper back into the stage around the
original physical holes. A foreign carrier crossing a cap is kept as
one literal rectangle through the full movie interval. -/
theorem finish_with_projected_phaseWrapper_four {P : Finset (Box 4)} (movie : Fin 4)
    (start : ℤ) (height : ℕ) (base wrapper physical foreign : Finset (Site 3)) (target : Finset (Site 4))
    (hH : ∀ R ∈ P, (R movie : ℕ) ∣ height) (hW : wrapper ⊆ base) (hPhys : physical ⊆ wrapper)
    (hNoTarget : Disjoint target (extrudedRegion movie start height wrapper))
    (hWrapper : FiniteRegionTiling (deleteAxisPalette P movie) ((wrapper \ physical) \ foreign))
    (hCentral : FiniteRegionTiling P
      (extrudedRegion movie start height base \
        ((target ∪ extrudedRegion movie start height foreign) ∪ extrudedRegion movie start height wrapper))) :
    FiniteRegionTiling P
      (extrudedRegion movie start height base \
        ((target ∪ extrudedRegion movie start height foreign) ∪ extrudedRegion movie start height physical)) := by
  let total := extrudedRegion movie start height base
  let W := extrudedRegion movie start height wrapper
  let F := extrudedRegion movie start height foreign
  let H := extrudedRegion movie start height physical
  have hW' : W ⊆ total := by
    intro u hu
    obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hW hp⟩
  have hInner := hWrapper.extruded movie start height hH
  rw [extrudedRegion_sdiff_set, extrudedRegion_sdiff_set] at hInner
  let added := (W \ H) \ F
  change FiniteRegionTiling P added at hInner
  have hDis : Disjoint (total \ ((target ∪ F) ∪ W)) added :=
    (Finset.sdiff_disjoint.mono_right Finset.subset_union_right).mono_right
      (Finset.sdiff_subset.trans Finset.sdiff_subset)
  have hPart : (total \ ((target ∪ F) ∪ W)) ∪ added = total \ ((target ∪ F) ∪ H) := by
    ext u
    have hPH (hu : u ∈ H) : u ∈ W := by
      obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hPhys hp⟩
    have hNH (hu : u ∈ W) : u ∉ target := fun ht => Finset.disjoint_left.mp hNoTarget ht hu
    simp only [added, Finset.mem_union, Finset.mem_sdiff]
    tauto
  exact hPart ▸ hCentral.union hInner hDis

end ContinuousRectangleTilings

end

/-! Literal carrier readback for an assembled phase collector. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings



/-- A full wrapper containing the two outer caps leaves the exterior
entirely in the central phase strip. This equality retains the actual
old cells and target windows on their original supports. -/
theorem phaseStrip_readback_of_reservedCaps (ambient : HalfOpenLatticeBox 4) (i : Fin 4)
    (start : ℤ) (length : ℕ) (hLo : ambient.lower i ≤ start)
    (hHi : start + (length : ℤ) ≤ ambient.upper i)
    (old target : Finset (Site 4))
    (hCap : ∀ u ∈ ambient.finsetCells, u i < start ∨ start + (length : ℤ) ≤ u i → u ∈ old) :
    let central := extrudedRegion i start length (projectedLatticeBox ambient i).finsetCells
    let clipped := old.filter fun u => start ≤ u i ∧ u i < start + (length : ℤ)
    central \ (clipped ∪ target) = ambient.finsetCells \ (old ∪ target) := by
  intro central clipped
  have hMembership (u : Site 4) : u ∈ central ↔
      u ∈ ambient.finsetCells ∧ start ≤ u i ∧ u i < start + (length : ℤ) := by
    have hBox : extrudedBox i start length (projectedLatticeBox ambient i) =
        ambient.axisSlab i start (start + (length : ℤ)) := by
      apply HalfOpenLatticeBox.ext <;> funext j <;>
        obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
      · simp [HalfOpenLatticeBox.axisSlab]
      · simp [HalfOpenLatticeBox.axisSlab, Function.update_of_ne (Fin.succAbove_ne i k),
          projectedLatticeBox, Fin.removeNth]
      · simp [HalfOpenLatticeBox.axisSlab]
      · simp [HalfOpenLatticeBox.axisSlab, Function.update_of_ne (Fin.succAbove_ne i k),
          projectedLatticeBox, Fin.removeNth]
    rw [show central = _ from extrudedRegion_box _ _ _ _, hBox, ambient.mem_axisSlab_finsetCells]
    constructor
    · rintro ⟨hl, hh, hBase⟩
      refine ⟨(ambient.mem_finsetCells_iff u).mpr ?_, hl, hh⟩
      intro j
      by_cases h : j = i
      · subst j
        exact ⟨hLo.trans hl, hh.trans_le hHi⟩
      · exact hBase j h
    · rintro ⟨hu, hl, hh⟩
      exact ⟨hl, hh, fun j _ => (ambient.mem_finsetCells_iff u).mp hu j⟩
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_union, hMembership, clipped, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hu, hl, hh⟩, hn⟩
    exact ⟨hu, fun h => hn (h.imp (fun h => ⟨h, hl, hh⟩) id)⟩
  · rintro ⟨hu, hn⟩
    have hl : start ≤ u i := le_of_not_gt (fun h => hn (Or.inl (hCap u hu (Or.inl h))))
    have hh : u i < start + (length : ℤ) := lt_of_not_ge (fun h => hn (Or.inl (hCap u hu (Or.inr h))))
    exact ⟨⟨hu, hl, hh⟩, fun h => hn (h.imp And.left id)⟩

end ContinuousRectangleTilings

end

/-! Stitch an arbitrary-residue phase collector from its literal positive charts. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

/-- The two caps are part of the projected wrapper. After filling the
central phase exterior, restore that wrapper around the original physical
columns. All terms are actual regions in the original four-dimensional box. -/
theorem TwoAxisCondition.finish_phaseCollector_with_caps_four_p2mProof_95aeaba3fce7 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) (axis : Fin 3) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (A : HalfOpenLatticeBox 3) (time : ℤ) (height : ℕ) (hHeight : (M : ℕ) ∣ height)
    (start : ℤ) (blocks : ℕ) (hAL : A.lower axis ≤ start)
    (hAU : start + ((blocks * (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis)
    (hOrdered : ∀ j, A.lower j ≤ A.upper j) (middle physical foreign : Finset (Site 3))
    (target : Finset (Site 4)) :
    let normal := movie.succAbove axis
    let finish := start + ((blocks * (M : ℕ) : ℕ) : ℤ)
    let cap := phaseCapCells A axis start finish
    let wrapper := cap ∪ middle
    let Q := ContinuousRectangleTilings.deleteAxisPalette P movie
    let full := extrudedBox movie time height A
    let blocked := extrudedRegion movie time height (wrapper ∪ foreign)
    let central := extrudedRegion normal start (blocks * (M : ℕ)) (projectedLatticeBox full normal).finsetCells
    middle ⊆ (A.axisSlab axis start finish).finsetCells →
    finiteRegionCharge Q middle = 0 →
    physical ⊆ wrapper →
    finiteRegionCharge Q (A.finsetCells \ physical) = 0 →
    Disjoint physical foreign →
    finiteRegionCharge Q (wrapper ∩ foreign) = 0 →
    Disjoint target (extrudedRegion movie time height wrapper) →
    (finiteRegionCharge Q ((wrapper \ physical) \ foreign) = 0 →
      FiniteRegionTiling Q ((wrapper \ physical) \ foreign)) →
    FiniteRegionTiling P (central \ ((blocked.filter fun u => start ≤ u normal ∧ u normal < finish) ∪ target)) →
    FiniteRegionTiling P
      (full.finsetCells \ ((target ∪ extrudedRegion movie time height foreign) ∪ extrudedRegion movie time height physical)) := by
  intro normal finish cap wrapper Q full blocked central hMiddle hMiddleCharge hPhysical hRaw hPhysicalForeign
    hForeign hTarget hWrapperFill hCentral
  have hFinish : start ≤ finish := by
    change start ≤ start + ((blocks * (M : ℕ) : ℕ) : ℤ)
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hMPeriod : (M : ℤ) ∣ finish - start := by
    dsimp only [finish]
    rw [add_sub_cancel_left]
    exact Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)
  have hQ (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  obtain ⟨hD, hCaps⟩ := phaseCaps_partition A axis start finish hAL hFinish hAU
  have hW : wrapper ⊆ A.finsetCells := by
    rw [← hCaps]
    exact Finset.union_subset Finset.subset_union_left (hMiddle.trans Finset.subset_union_right)
  have hRegion : (wrapper \ physical) \ foreign = wrapper \ (physical ∪ (wrapper ∩ foreign)) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have hZF : finiteRegionCharge Q ((wrapper \ physical) \ foreign) = 0 := by
    rw [hRegion]
    exact (hP.deleteAxisPalette movie).phaseCapWrapper_residual_charge_zero_three M hQ A axis start finish
      hOrdered hAL hFinish hAU hMPeriod middle physical (wrapper ∩ foreign)
      hMiddle hMiddleCharge (hPhysical.trans hW) hRaw
      (Finset.union_subset hPhysical Finset.inter_subset_left)
      (hPhysicalForeign.mono_right Finset.inter_subset_right) hForeign
  have hCapsCovered (u : Site 4) (hu : u ∈ full.finsetCells)
      (hCap : u normal < start ∨ finish ≤ u normal) : u ∈ blocked := by
    have hu' := (mem_extrudedRegion movie time height A.finsetCells u).mp
      ((extrudedRegion_box movie time height A).symm ▸ hu)
    have hLeft := (A.mem_finsetCells_iff (movie.removeNth u)).mp hu'.2.2
    change (movie.removeNth u) axis < start ∨ finish ≤ (movie.removeNth u) axis at hCap
    have hInCap : movie.removeNth u ∈ cap := by
      rcases hCap with h | h
      · exact Finset.mem_union_left _ ((A.mem_axisSlab_finsetCells axis (A.lower axis) start _).mpr
          ⟨(hLeft axis).1, h, fun j _ => hLeft j⟩)
      · exact Finset.mem_union_right _ ((A.mem_axisSlab_finsetCells axis finish (A.upper axis) _).mpr
          ⟨h, (hLeft axis).2, fun j _ => hLeft j⟩)
    exact (mem_extrudedRegion _ _ _ _ _).mpr
      ⟨hu'.1, hu'.2.1, Finset.mem_union_left _ (Finset.mem_union_left _ hInCap)⟩
  have hLow : full.lower normal ≤ start := by
    simpa only [full, normal, extrudedBox_transverse_lower] using hAL
  have hHigh : finish ≤ full.upper normal := by
    simpa only [full, normal, extrudedBox_transverse_upper] using hAU
  have hExact := phaseStrip_readback_of_reservedCaps full normal start (blocks * (M : ℕ)) hLow hHigh
    blocked target hCapsCovered
  have hExt : extrudedRegion movie time height (wrapper ∪ foreign) =
      extrudedRegion movie time height wrapper ∪ extrudedRegion movie time height foreign := by
    ext u
    simp only [mem_extrudedRegion, Finset.mem_union]
    tauto
  rw [hExact, ← extrudedRegion_box, show blocked = _ from hExt] at hCentral
  have hChange : (extrudedRegion movie time height wrapper ∪ extrudedRegion movie time height foreign) ∪ target =
      (target ∪ extrudedRegion movie time height foreign) ∪ extrudedRegion movie time height wrapper := by
    ac_rfl
  rw [hChange] at hCentral
  rw [← extrudedRegion_box]
  exact finish_with_projected_phaseWrapper_four movie time height A.finsetCells wrapper physical foreign target
    (fun R hR => (hM R hR movie).trans hHeight) hW hPhysical hTarget (hWrapperFill hZF) hCentral

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.finish_phaseCollector_with_caps_four_p2mProof_95aeaba3fce7 := @ContinuousRectangleTilings.TwoAxisCondition.finish_phaseCollector_with_caps_four_p2mProof_95aeaba3fce7
