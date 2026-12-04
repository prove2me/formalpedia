-- Prove2me | Definitions.hex_86.hex_5d.Def_RectangleTilingsWallPhaseStationaryEnclosure
-- name    : RectangleTilingsWallPhaseStationaryEnclosure
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:50:56.985155+00:00
-- url     : https://prove2.me/theorems/865da096-29ef-5351-ad8a-34520b4be2e1
-- title:
--   RectangleTilingsWallPhaseStationaryEnclosure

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
import Definitions.hex_df.hex_b8.Def_RectangleTilingsOrdinaryStationaryEnclosures
import Definitions.hex_0b.hex_b3.Def_RectangleTilingsWallPhaseAtlas
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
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

/-! Restore stationary rods that touch off-phase transverse walls. -/
set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings

namespace WallPhaseAtlas

variable {B : HalfOpenLatticeBox 3} {grid : Site 3} {mesh period fat reach : ℕ}
  (A : WallPhaseAtlas B grid mesh period fat reach)

/-- The short interval uses its actual attached wall, if any. Its opposite
face then uses the chosen inset in precisely that wall's period phase. -/
theorem stationary_helper_interval
    (raw regular : HalfOpenLatticeBox 3) (j : Fin 3) (threshold bound : ℕ)
    (hMesh : 0 < mesh) (hThreshold : 0 < threshold) (hT : threshold ≤ mesh) (hR : bound + threshold ≤ reach)
    (hD : period ∣ mesh)
    (hPos : raw.lower j < raw.upper j)
    (hWidth : raw.upper j - raw.lower j ≤ (bound : ℤ))
    (hFit : raw.IsNestedIn regular) (hInside : regular.IsNestedIn B)
    (hCut : IsCoarseAtlasCut B grid mesh fat j (regular.lower j) ∧
      IsCoarseAtlasCut B grid mesh fat j (regular.upper j))
    (hLo : if raw.lower j - B.lower j < 4 * (mesh : ℤ) then regular.lower j = B.lower j
      else (mesh : ℤ) ≤ raw.lower j - regular.lower j ∧ B.lower j < regular.lower j ∧
        regular.lower j ≡ grid j [ZMOD (mesh : ℤ)])
    (hHi : if B.upper j - raw.upper j < 4 * (mesh : ℤ) then regular.upper j = B.upper j
      else (mesh : ℤ) ≤ regular.upper j - raw.upper j ∧ regular.upper j < B.upper j ∧
        regular.upper j ≡ grid j [ZMOD (mesh : ℤ)])
    (hGrow : raw.lower j - regular.lower j ≤ 4 * (mesh : ℤ) ∧
      regular.upper j - raw.upper j ≤ 4 * (mesh : ℤ))
    (hWallLo : raw.lower j = B.lower j ∨ 4 * (mesh : ℤ) ≤ raw.lower j - B.lower j)
    (hWallHi : raw.upper j = B.upper j ∨ 4 * (mesh : ℤ) ≤ B.upper j - raw.upper j) :
    let grow := max (4 * mesh) (reach + 2 * mesh)
    ∃ lo hi : ℤ,
      B.lower j ≤ lo ∧ lo ≤ raw.lower j ∧ raw.upper j ≤ hi ∧ hi ≤ B.upper j ∧
      A.Cut j lo ∧ A.Cut j hi ∧ (period : ℤ) ∣ hi - lo ∧
      (raw.lower j = lo ∨ (threshold : ℤ) ≤ raw.lower j - lo) ∧
      (raw.upper j = hi ∨ (threshold : ℤ) ≤ hi - raw.upper j) ∧
      raw.lower j - lo ≤ (grow : ℤ) ∧ hi - raw.upper j ≤ (grow : ℤ) ∧
      (raw.lower j ≠ lo ∨ raw.upper j ≠ hi) := by
  intro grow
  have hT' := Int.ofNat_le.mpr hT
  have hMesh' := Int.natCast_pos.mpr hMesh
  have hR' : (bound : ℤ) + threshold ≤ reach := by exact_mod_cast hR
  have hG₀ : 4 * (mesh : ℤ) ≤ (grow : ℤ) := by exact_mod_cast (le_max_left (4 * mesh) (reach + 2 * mesh))
  have hG₁ : (reach : ℤ) + 2 * (mesh : ℤ) ≤ (grow : ℤ) := by
    exact_mod_cast (le_max_right (4 * mesh) (reach + 2 * mesh))
  have hLow := A.low_range j
  have hHigh := A.high_range j
  have hB := A.wide j
  have hf := Int.natCast_nonneg fat
  have ht := Int.natCast_pos.mpr hThreshold
  by_cases hl : raw.lower j = B.lower j
  · have hP : (period : ℤ) ∣ A.low j - B.lower j :=
      Int.modEq_iff_dvd.mp (A.low_phase j).symm
    exact ⟨B.lower j, A.low j, le_rfl, hl.ge, by omega, by omega, Or.inl (Or.inl rfl), Or.inr (Or.inl rfl),
      hP, Or.inl hl, Or.inr (by omega), by omega, by omega, Or.inr (by omega)⟩
  by_cases hu : raw.upper j = B.upper j
  · have hP : (period : ℤ) ∣ B.upper j - A.high j :=
      Int.modEq_iff_dvd.mp (A.high_phase j)
    exact ⟨A.high j, B.upper j, by omega, by omega, hu.le, le_rfl, Or.inr (Or.inr rfl), Or.inl (Or.inr (Or.inl rfl)),
      hP, Or.inr (by omega), Or.inl hu, by omega, by omega, Or.inl (by omega)⟩
  rw [if_neg (not_lt_of_ge (hWallLo.resolve_left hl))] at hLo
  rw [if_neg (not_lt_of_ge (hWallHi.resolve_left hu))] at hHi
  have hPhase := hHi.2.2.sub hLo.2.2
  rw [sub_self] at hPhase
  have hP : (period : ℤ) ∣ regular.upper j - regular.lower j :=
    (Int.natCast_dvd_natCast.mpr hD).trans (Int.modEq_zero_iff_dvd.mp hPhase)
  exact ⟨regular.lower j, regular.upper j, (hInside j).1, (hFit j).1, (hFit j).2.2, (hInside j).2.2,
    Or.inl hCut.1, Or.inl hCut.2, hP, Or.inr (hT'.trans hLo.1), Or.inr (hT'.trans hHi.1),
    hGrow.1.trans hG₀, hGrow.2.trans hG₀, Or.inl (by have hh := hLo.1; omega)⟩

end WallPhaseAtlas

/-- Every genuinely wall-attached stationary run has a neutral enclosure
on the augmented common atlas, including a run touching two off-phase
upper faces. Its literal positive annulus uses the unchanged raw run. -/
theorem TwoAxisCondition.exists_wallPhaseStationaryEnclosure_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ {B : HalfOpenLatticeBox 3} {grid : Site 3} {mesh period fat reach : ℕ}
      (A : WallPhaseAtlas B grid mesh period fat reach)
      (_hSides : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ period)
      (raw : HalfOpenLatticeBox 3) (bound : ℕ) (own helper : Fin 3),
    let grow := max (4 * mesh) (reach + 2 * mesh)
    helper ≠ own → threshold ≤ mesh → fat ≤ mesh → period ∣ mesh →
    bound + threshold ≤ reach →
    raw.IsNestedIn B → (∀ j, (threshold : ℤ) ≤ raw.upper j - raw.lower j) →
    (∀ j, raw.lower j = B.lower j ∨ (threshold : ℤ) ≤ raw.lower j - B.lower j) →
    (∀ j, raw.upper j = B.upper j ∨ (threshold : ℤ) ≤ B.upper j - raw.upper j) →
    (∀ j ≠ own, raw.upper j - raw.lower j ≤ (bound : ℤ)) →
    (∀ j ≠ own, (bound : ℤ) + 2 * (grow : ℤ) < B.upper j - B.lower j) →
    (raw.lower helper = B.lower helper ∨ 4 * (mesh : ℤ) ≤ raw.lower helper - B.lower helper) →
    (raw.upper helper = B.upper helper ∨ 4 * (mesh : ℤ) ≤ B.upper helper - raw.upper helper) →
    finiteRegionCharge Q raw.finsetCells = 0 →
    ∃ E : HalfOpenLatticeBox 3,
      raw.IsNestedIn E ∧ E.IsNestedIn B ∧ ProjectedRodExterior.NonspanningTwo B E ∧
      (∀ j, A.Cut j (E.lower j) ∧ A.Cut j (E.upper j)) ∧
      (∀ j, raw.lower j - E.lower j ≤ (grow : ℤ) ∧ E.upper j - raw.upper j ≤ (grow : ℤ)) ∧
      (∀ j ≠ own, E.upper j - E.lower j ≤ (bound : ℤ) + 2 * (grow : ℤ)) ∧
      FiniteRegionTiling Q (E.finsetCells \ raw.finsetCells) := by
  obtain ⟨threshold, hT, fill⟩ := hQ.exists_largeHoleFiller_three
  refine ⟨threshold, hT, ?_⟩
  intro B grid mesh period fat reach A hSides raw bound own helper grow
    hDiff hThreshold hFat hD hReach hRaw hWidth hLo hHi hShort hAmbient hNearLo hNearHi hZero
  have hMesh := hT.trans_le hThreshold
  have hMesh' := Int.natCast_pos.mpr hMesh
  have hT' := Int.natCast_pos.mpr hT
  have hThreshold' := Int.ofNat_le.mpr hThreshold
  have hPos (j : Fin 3) : raw.lower j < raw.upper j := by have h := hWidth j; omega
  obtain ⟨R, hR, hB, hCut, hGrow, hLow, hHigh⟩ :=
    exists_phaseEnclosure_with_near_walls B raw grid mesh fat hMesh hFat hRaw hPos
  obtain ⟨lo, hi, hlo, hloR, hhiR, hhi, hCutL, hCutU, hPeriod, hLower, hUpper, hGrowthL, hGrowthU, hOpen⟩ :=
    A.stationary_helper_interval raw R helper threshold bound hMesh hT hThreshold hReach hD (hPos helper)
      (hShort helper hDiff) hR hB (hCut helper) (hLow helper) (hHigh helper) (hGrow helper) hNearLo hNearHi
  let E := R.axisSlab helper lo hi
  have heal : E.lower helper = lo ∧ E.upper helper = hi := by simp [E, HalfOpenLatticeBox.axisSlab]
  have elsewhere (j : Fin 3) (hj : j ≠ helper) : E.lower j = R.lower j ∧ E.upper j = R.upper j := by
    simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hIn : raw.IsNestedIn E := fun j => by
    by_cases hj : j = helper
    · subst j
      rw [heal.1, heal.2]
      exact ⟨hloR, (hPos helper).le, hhiR⟩
    · rw [(elsewhere j hj).1, (elsewhere j hj).2]
      exact hR j
  have hOut : E.IsNestedIn B := fun j => by
    by_cases hj : j = helper
    · subst j
      rw [heal.1, heal.2]
      exact ⟨hlo, hloR.trans ((hPos helper).le.trans hhiR), hhi⟩
    · rw [(elsewhere j hj).1, (elsewhere j hj).2]
      exact hB j
  have hCost (j : Fin 3) :
      raw.lower j - E.lower j ≤ (grow : ℤ) ∧ E.upper j - raw.upper j ≤ (grow : ℤ) := by
    by_cases hj : j = helper
    · subst j
      rw [heal.1, heal.2]
      exact ⟨hGrowthL, hGrowthU⟩
    · rw [(elsewhere j hj).1, (elsewhere j hj).2]
      have hm : 4 * (mesh : ℤ) ≤ (grow : ℤ) := by exact_mod_cast (le_max_left (4 * mesh) (reach + 2 * mesh))
      exact ⟨(hGrow j).1.trans hm, (hGrow j).2.trans hm⟩
  have hNoSpan (j : Fin 3) (hj : j ≠ own) : B.lower j < E.lower j ∨ E.upper j < B.upper j := by
    have h := hCost j
    have ht := hShort j hj
    have ha := hAmbient j hj
    omega
  have hMore : ∃ j : Fin 3, j ≠ own ∧ j ≠ helper := by fin_cases own <;> fin_cases helper <;> decide
  obtain ⟨j, hjO, hjH⟩ := hMore
  refine ⟨E, hIn, hOut, ⟨helper, j, hjH.symm, hNoSpan helper hDiff, hNoSpan j hjO⟩, ?_, hCost, ?_, ?_⟩
  · intro i
    by_cases he : i = helper
    · subst i
      rw [heal.1, heal.2]
      exact ⟨hCutL,hCutU⟩
    · rw [(elsewhere i he).1, (elsewhere i he).2]
      exact ⟨Or.inl (hCut i).1, Or.inl (hCut i).2⟩
  · intro i hi
    have h := hCost i
    have hh := hShort i hi
    omega
  · have hAllLo (i : Fin 3) : raw.lower i = E.lower i ∨ (threshold : ℤ) ≤ raw.lower i - E.lower i := by
      by_cases he : i = helper
      · subst i
        rw [heal.1]
        exact hLower
      · rw [(elsewhere i he).1]
        have h := hLow i
        split_ifs at h
        · simpa only [h] using hLo i
        · exact Or.inr (hThreshold'.trans h.1)
    have hAllHi (i : Fin 3) : raw.upper i = E.upper i ∨ (threshold : ℤ) ≤ E.upper i - raw.upper i := by
      by_cases he : i = helper
      · subst i
        rw [heal.2]
        exact hUpper
      · rw [(elsewhere i he).2]
        have h := hHigh i
        split_ifs at h
        · simpa only [h] using hHi i
        · exact Or.inr (hThreshold'.trans h.1)
    have hOpenJ : raw.lower j ≠ E.lower j ∨ raw.upper j ≠ E.upper j := by
      rw [(elsewhere j hjH).1, (elsewhere j hjH).2]
      have hWide := A.wide j
      have hR : (bound : ℤ) + threshold ≤ reach := by exact_mod_cast hReach
      have hCost' := hAmbient j hjO
      have hGrow' : 4 * (mesh : ℤ) ≤ (grow : ℤ) := by exact_mod_cast (le_max_left (4 * mesh) (reach + 2 * mesh))
      have hShort' := hShort j hjO
      by_cases h : raw.lower j - B.lower j < 4 * (mesh : ℤ)
      · have hNot : ¬ B.upper j - raw.upper j < 4 * (mesh : ℤ) := by omega
        exact Or.inr (by have hh := ((if_neg hNot) ▸ hHigh j).1; omega)
      · exact Or.inl (by have hh := ((if_neg h) ▸ hLow j).1; omega)
    have hEP : (period : ℤ) ∣ E.upper helper - E.lower helper := by rw [heal.1, heal.2]; exact hPeriod
    have hCharge := hQ.latticeBoxCharge_zero_of_one_multiple_side_three period hSides E
      (fun i => (hOut i).2.1) helper hEP
    apply fill E raw hIn hWidth hAllLo hAllHi ⟨helper, j, hjH.symm, by simpa only [heal.1, heal.2] using hOpen, hOpenJ⟩
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hIn.finsetCells_subset, hCharge, hZero, sub_zero]

end ContinuousRectangleTilings


