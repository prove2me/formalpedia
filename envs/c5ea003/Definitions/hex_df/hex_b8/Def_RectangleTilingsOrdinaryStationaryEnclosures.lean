-- Prove2me | Definitions.hex_df.hex_b8.Def_RectangleTilingsOrdinaryStationaryEnclosures
-- name    : RectangleTilingsOrdinaryStationaryEnclosures
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:48:55.416777+00:00
-- url     : https://prove2.me/theorems/dfb8034a-1f3d-5b01-ad4f-ad1819a95155
-- title:
--   RectangleTilingsOrdinaryStationaryEnclosures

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c8.hex_a6.Def_RectangleTilingsLargeHoleAnnulus
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Restore literal stationary rods inside the common event-grid enclosures. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

/-- A nearby wall can be retained exactly. This keeps the required early
wall clearance independent of the later common mesh. A distant side is
rounded to the actual common atlas phase. -/
theorem exists_phaseEnclosure_with_near_walls
    (B raw : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat : ℕ)
    (hMesh : 0 < mesh) (hFat : fat ≤ mesh) (hNest : raw.IsNestedIn B)
    (hPos : ∀ j, raw.lower j < raw.upper j) :
    ∃ E : HalfOpenLatticeBox 3,
      raw.IsNestedIn E ∧ E.IsNestedIn B ∧
      (∀ j, IsCoarseAtlasCut B phase mesh fat j (E.lower j) ∧
        IsCoarseAtlasCut B phase mesh fat j (E.upper j)) ∧
      (∀ j, raw.lower j - E.lower j ≤ 4 * (mesh : ℤ) ∧
        E.upper j - raw.upper j ≤ 4 * (mesh : ℤ)) ∧
      (∀ j, if raw.lower j - B.lower j < 4 * (mesh : ℤ) then
          E.lower j = B.lower j
        else (mesh : ℤ) ≤ raw.lower j - E.lower j ∧ B.lower j < E.lower j ∧
          E.lower j ≡ phase j [ZMOD (mesh : ℤ)]) ∧
      (∀ j, if B.upper j - raw.upper j < 4 * (mesh : ℤ) then
          E.upper j = B.upper j
        else (mesh : ℤ) ≤ E.upper j - raw.upper j ∧ E.upper j < B.upper j ∧
          E.upper j ≡ phase j [ZMOD (mesh : ℤ)]) := by
  let lower (j : Fin 3) := if raw.lower j - B.lower j < 4 * (mesh : ℤ) then B.lower j else raw.lower j
  let upper (j : Fin 3) := if B.upper j - raw.upper j < 4 * (mesh : ℤ) then B.upper j else raw.upper j
  let R : HalfOpenLatticeBox 3 := ⟨lower, upper⟩
  have hRlo (j : Fin 3) : B.lower j ≤ R.lower j ∧ R.lower j ≤ raw.lower j := by
    have h := (hNest j).1
    change B.lower j ≤ lower j ∧ lower j ≤ raw.lower j
    unfold lower
    split <;> omega
  have hRhi (j : Fin 3) : raw.upper j ≤ R.upper j ∧ R.upper j ≤ B.upper j := by
    have h := (hNest j).2.2
    change raw.upper j ≤ upper j ∧ upper j ≤ B.upper j
    unfold upper
    split <;> omega
  have hRN : raw.IsNestedIn R := fun j => ⟨(hRlo j).2, (hPos j).le, (hRhi j).1⟩
  have hRP (j : Fin 3) : R.lower j < R.upper j :=
    (hRlo j).2.trans_lt ((hPos j).trans_le (hRhi j).1)
  obtain ⟨E, hRE, hEB, hGrid, hCaps⟩ := exists_phaseControlledEnclosure B R phase mesh fat hMesh hFat
    (fun j => ⟨(hRlo j).1, (hRP j).le, (hRhi j).2⟩) hRP
    (by
      intro j
      change lower j = B.lower j ∨ 4 * (mesh : ℤ) ≤ lower j - B.lower j
      unfold lower
      split <;> omega)
    (by
      intro j
      change upper j = B.upper j ∨ 4 * (mesh : ℤ) ≤ B.upper j - upper j
      unfold upper
      split <;> omega)
  have hLo (j : Fin 3) :
      (if raw.lower j - B.lower j < 4 * (mesh : ℤ) then E.lower j = B.lower j
        else (mesh : ℤ) ≤ raw.lower j - E.lower j ∧ B.lower j < E.lower j ∧
          E.lower j ≡ phase j [ZMOD (mesh : ℤ)]) ∧ raw.lower j - E.lower j ≤ 4 * (mesh : ℤ) := by
    have hp := Int.natCast_pos.mpr hMesh
    by_cases close : raw.lower j - B.lower j < 4 * (mesh : ℤ)
    · have hr : R.lower j = B.lower j := if_pos close
      have h := (hEB j).1
      have h' := (hRE j).1
      simp only [if_pos close]
      exact ⟨by omega, by omega⟩
    · have hr : R.lower j = raw.lower j := if_neg close
      have hFar : B.lower j + 4 * (mesh : ℤ) ≤ raw.lower j := by omega
      have hGrow := (hCaps j).2.2.2
      rw [hr] at hGrow
      have hInner := ((hCaps j).1.resolve_left (by omega)).trans_eq (by rw [hr])
      have hFarLo : B.lower j < E.lower j := by omega
      have hUpper := (hNest j).2.2
      have hRaw := hPos j
      have hIn := (hRE j).1
      have hFarHi : E.lower j < B.upper j := by omega
      have hPhase := (((hGrid j).1.resolve_left hFarLo.ne').resolve_left hFarHi.ne).1
      simp only [if_neg close]
      exact ⟨⟨hInner, hFarLo, hPhase⟩, by omega⟩
  have hHi (j : Fin 3) :
      (if B.upper j - raw.upper j < 4 * (mesh : ℤ) then E.upper j = B.upper j
        else (mesh : ℤ) ≤ E.upper j - raw.upper j ∧ E.upper j < B.upper j ∧
          E.upper j ≡ phase j [ZMOD (mesh : ℤ)]) ∧ E.upper j - raw.upper j ≤ 4 * (mesh : ℤ) := by
    have hp := Int.natCast_pos.mpr hMesh
    by_cases close : B.upper j - raw.upper j < 4 * (mesh : ℤ)
    · have hr : R.upper j = B.upper j := if_pos close
      have h := (hEB j).2.2
      have h' := (hRE j).2.2
      simp only [if_pos close]
      exact ⟨by omega, by omega⟩
    · have hr : R.upper j = raw.upper j := if_neg close
      have hFar : raw.upper j + 4 * (mesh : ℤ) ≤ B.upper j := by omega
      have hGrow := (hCaps j).2.2.1
      rw [hr] at hGrow
      have hInner := ((hCaps j).2.1.resolve_left (by omega)).trans_eq (by rw [hr])
      have hFarHi : E.upper j < B.upper j := by omega
      have hLower := (hNest j).1
      have hRaw := hPos j
      have hIn := (hRE j).2.2
      have hFarLo : B.lower j < E.upper j := by omega
      have hPhase := (((hGrid j).2.resolve_left hFarLo.ne').resolve_left hFarHi.ne).1
      simp only [if_neg close]
      exact ⟨⟨hInner, hFarHi, hPhase⟩, by omega⟩
  refine ⟨E, ?_, hEB, hGrid, fun j => ⟨(hLo j).2, (hHi j).2⟩,
    fun j => (hLo j).1, fun j => (hHi j).1⟩
  intro j
  exact ⟨((hRE j).1.trans (hRN j).1), (hRN j).2.1, (hRN j).2.2.trans (hRE j).2.2⟩

/-- A neutral stationary rod admits an independently tiled coarse enclosure.
The early thickness and wall-gap threshold is fixed before the common
mesh. One wholly interior helper direction makes the enclosure neutral. -/
theorem TwoAxisCondition.exists_positiveOrdinaryStationaryEnclosure_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ))
      (B raw : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat shortWidth : ℕ) (own helper : Fin 3),
      threshold ≤ mesh → fat ≤ mesh → (M : ℕ) ∣ mesh →
      raw.IsNestedIn B → (∀ j, (threshold : ℤ) ≤ raw.upper j - raw.lower j) →
      (∀ j, raw.lower j = B.lower j ∨ (threshold : ℤ) ≤ raw.lower j - B.lower j) →
      (∀ j, raw.upper j = B.upper j ∨ (threshold : ℤ) ≤ B.upper j - raw.upper j) →
      (∀ j ≠ own, raw.upper j - raw.lower j ≤ (shortWidth : ℤ)) →
      (∀ j ≠ own, (shortWidth : ℤ) + 8 * (mesh : ℤ) < B.upper j - B.lower j) →
      4 * (mesh : ℤ) ≤ raw.lower helper - B.lower helper →
      4 * (mesh : ℤ) ≤ B.upper helper - raw.upper helper →
      finiteRegionCharge Q raw.finsetCells = 0 →
      ∃ E : HalfOpenLatticeBox 3,
        raw.IsNestedIn E ∧ E.IsNestedIn B ∧ ProjectedRodExterior.NonspanningTwo B E ∧
        (∀ j, IsCoarseAtlasCut B phase mesh fat j (E.lower j) ∧
          IsCoarseAtlasCut B phase mesh fat j (E.upper j)) ∧
        (∀ j, raw.lower j - E.lower j ≤ 4 * (mesh : ℤ) ∧ E.upper j - raw.upper j ≤ 4 * (mesh : ℤ)) ∧
        (∀ j ≠ own, E.upper j - E.lower j ≤ (shortWidth : ℤ) + 8 * (mesh : ℤ)) ∧
        FiniteRegionTiling Q (E.finsetCells \ raw.finsetCells) := by
  obtain ⟨threshold, hThreshold, fill⟩ := hQ.exists_largeHoleFiller_three
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM B raw phase mesh fat shortWidth own helper hThresholdMesh hFat hMeshPeriod
    hNest hWidth hLower hUpper hShort hAmbient hHelperLo hHelperHi hRawCharge
  have hMesh := hThreshold.trans_le hThresholdMesh
  have hMesh' := Int.natCast_pos.mpr hMesh
  have hThreshold' := Int.natCast_pos.mpr hThreshold
  have hThresholdMesh' := Int.ofNat_le.mpr hThresholdMesh
  have hPos (j : Fin 3) : raw.lower j < raw.upper j := by have h := hWidth j; omega
  obtain ⟨E, hIn, hOut, hGrid, hGrow, hLo, hHi⟩ :=
    exists_phaseEnclosure_with_near_walls B raw phase mesh fat hMesh hFat hNest hPos
  have hShortAxes (j : Fin 3) (hj : j ≠ own) :
      B.lower j < E.lower j ∨ E.upper j < B.upper j := by
    have h1 := hGrow j
    have h2 := hShort j hj
    have h3 := hAmbient j hj
    omega
  let j : Fin 3 := own.succAbove (0 : Fin 2)
  let k : Fin 3 := own.succAbove (1 : Fin 2)
  have hne : j ≠ k := fun h => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective h)
  have hj : j ≠ own := Fin.succAbove_ne _ _
  have hk : k ≠ own := Fin.succAbove_ne _ _
  have far (i : Fin 3) (hi : i ≠ own) :
      raw.lower i ≠ E.lower i ∨ raw.upper i ≠ E.upper i := by
    have h1 := hGrow i
    have h2 := hShort i hi
    have h3 := hAmbient i hi
    by_cases h : raw.lower i - B.lower i < 4 * (mesh : ℤ)
    · have hu : ¬ B.upper i - raw.upper i < 4 * (mesh : ℤ) := by omega
      exact Or.inr (by have hh := ((if_neg hu) ▸ hHi i).1; omega)
    · exact Or.inl (by have hh := ((if_neg h) ▸ hLo i).1; omega)
  have lower (i : Fin 3) : raw.lower i = E.lower i ∨ (threshold : ℤ) ≤ raw.lower i - E.lower i := by
    have h := hLo i
    split_ifs at h with close
    · simpa only [h] using hLower i
    · exact Or.inr (hThresholdMesh'.trans h.1)
  have upper (i : Fin 3) : raw.upper i = E.upper i ∨ (threshold : ℤ) ≤ E.upper i - raw.upper i := by
    have h := hHi i
    split_ifs at h with close
    · simpa only [h] using hUpper i
    · exact Or.inr (hThresholdMesh'.trans h.1)
  have hEP : (M : ℤ) ∣ E.upper helper - E.lower helper := by
    have lo := hLo helper
    have hi := hHi helper
    rw [if_neg (not_lt_of_ge hHelperLo)] at lo
    rw [if_neg (not_lt_of_ge hHelperHi)] at hi
    have both := hi.2.2.sub lo.2.2
    rw [sub_self] at both
    exact (Int.natCast_dvd_natCast.mpr hMeshPeriod).trans (Int.modEq_zero_iff_dvd.mp both)
  have hEnclosureCharge : finiteRegionCharge Q E.finsetCells = 0 :=
    hQ.latticeBoxCharge_zero_of_one_multiple_side_three M hM E (fun i => (hOut i).2.1) helper hEP
  refine ⟨E, hIn, hOut, ⟨j, k, hne, hShortAxes j hj, hShortAxes k hk⟩, hGrid, hGrow, ?_, ?_⟩
  · intro i hi
    have h := hShort i hi
    have e := hGrow i
    omega
  · apply fill E raw hIn hWidth lower upper ⟨j, k, hne, far j hj, far k hk⟩
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hIn.finsetCells_subset, hRawCharge, hEnclosureCharge, sub_zero]

end ContinuousRectangleTilings


