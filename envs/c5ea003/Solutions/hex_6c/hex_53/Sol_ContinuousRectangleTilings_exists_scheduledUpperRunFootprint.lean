-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_scheduledUpperRunFootprint
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:07:10.294708+00:00
-- url     : https://prove2.me/submissions/a49010bc-09fe-452a-bbcc-47fb68cb8096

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Theorems.hex_50.hex_58.Thm_ContinuousRectangleTilings_exists_longHoleEnclosure_separate_padding

/-! Select an actual cap-extended event footprint and retain its
quantitative projected enclosure margins for a split source export. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_scheduledUpperRunFootprint_p2mProof_efd1c65f2f81
    {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4} (hn : normal ≠ movie)
    (M : ℕ+) {minimum bound clearance : ℕ}
    (hGeom : DirectionalHoleAdmissible A B movie (M : ℕ) minimum bound clearance (.baseRun normal hn))
    (hWide : ∀ j ≠ normal, j ≠ movie → (bound : ℤ) < A.upper j - A.lower j)
    (bottom top basePadding moviePadding margin : ℕ) (band : EventInterval)
    (hClear : basePadding + (M : ℕ) + margin ≤ clearance) :
    let start := directionalRunWindowLower A B movie band
    let finish := directionalRunWindowUpper A B movie band
    A.lower movie ≤ start → finish ≤ A.upper movie →
    runBandLower A movie bottom band ≤ start → finish ≤ runBandUpper A movie top band →
    (start = B.lower movie ∨ start + (moviePadding : ℤ) ≤ B.lower movie) →
    B.upper movie + (moviePadding : ℤ) ≤ finish →
    ∃ (F : ScheduledRunFootprint A B movie normal M bottom top (bound + 2 * basePadding + (M : ℕ)) band)
      (exit : Fin 3), normal.succAbove exit = movie ∧
      let H := projectedLatticeBox B normal
      let E := projectedLatticeBox F.reserve normal
      let pad (j : Fin 3) := if j = exit then moviePadding else basePadding
      H.IsNestedIn E ∧
      (∀ j, (H.lower j = E.lower j ∨ (pad j : ℤ) ≤ H.lower j - E.lower j) ∧
        (H.upper j = E.upper j ∨ (pad j : ℤ) ≤ E.upper j - H.upper j)) ∧
      (∀ j, (pad j : ℤ) ≤ (H.lower j - E.lower j) + (E.upper j - H.upper j)) ∧
      H.upper exit + (moviePadding : ℤ) ≤ E.upper exit := by
  intro start finish hStart hFinish hBandL hBandU hBefore hAfter
  obtain ⟨axis, hAxis⟩ := Fin.exists_succAbove_eq (Ne.symm hn)
  let Ap := projectedLatticeBox A normal
  let H := projectedLatticeBox B normal
  have hTrans (j : Fin 3) (hj : j ≠ axis) : normal.succAbove j ≠ movie := by
    intro he
    exact hj (Fin.succAbove_right_injective (he.trans hAxis.symm))
  have hBbound (j : Fin 3) : H.upper j - H.lower j ≤ (bound : ℤ) :=
    hGeom.side_condition.2 (normal.succAbove j) (Fin.succAbove_ne _ _)
  have hAwide (j : Fin 3) (hj : j ≠ axis) : (bound : ℤ) < Ap.upper j - Ap.lower j :=
    hWide _ (Fin.succAbove_ne _ _) (hTrans j hj)
  have hAbdy (j : Fin 3) (hj : j ≠ axis) :
      (H.lower j = Ap.lower j ∨ ((basePadding + (M : ℕ) + margin : ℕ) : ℤ) ≤ H.lower j - Ap.lower j) ∧
      (H.upper j = Ap.upper j ∨ ((basePadding + (M : ℕ) + margin : ℕ) : ℤ) ≤ Ap.upper j - H.upper j) := by
    have h := hGeom.boundary_gaps (normal.succAbove j)
    simp only [DirectionalHoleKind.requiredGap.eq_def, if_neg (hTrans j hj),
      if_neg (Fin.succAbove_ne _ _)] at h
    exact ⟨h.1.imp id ((Int.ofNat_le.mpr hClear).trans),
      h.2.imp id ((Int.ofNat_le.mpr hClear).trans)⟩
  have hAlo : Ap.lower axis = A.lower movie := congrArg A.lower hAxis
  have hAhi : Ap.upper axis = A.upper movie := congrArg A.upper hAxis
  have hHlo : H.lower axis = B.lower movie := congrArg B.lower hAxis
  have hHhi : H.upper axis = B.upper movie := congrArg B.upper hAxis
  obtain ⟨E, hENest, hHNest, hLo, hUP, hPer, hWidth, hBdy, hSpace⟩ :=
    exists_longHoleEnclosure_separate_padding Ap H axis M basePadding moviePadding margin bound start finish
      (fun j => hGeom.nested (normal.succAbove j)) hBbound hAwide hAbdy
      (by simpa only [hAlo, hHlo] using And.intro hStart hBefore)
      (by simpa only [hAhi, hHhi] using And.intro hAfter hFinish)
  let len := (B.upper normal - B.lower normal).toNat
  have hCast : (len : ℤ) = B.upper normal - B.lower normal :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hGeom.nested normal).2.1)
  let W := extrudedBox normal (B.lower normal) len E
  have hWL : W.lower normal = B.lower normal := extrudedBox_normal_lower _ _ _ _
  have hWU : W.upper normal = B.upper normal := by rw [extrudedBox_normal_upper, hCast]; ring
  have hWL' (j : Fin 3) : W.lower (normal.succAbove j) = E.lower j := extrudedBox_transverse_lower _ _ _ _ _
  have hWU' (j : Fin 3) : W.upper (normal.succAbove j) = E.upper j := extrudedBox_transverse_upper _ _ _ _ _
  have hMortLo : W.lower movie = start := (congrArg W.lower hAxis).symm.trans ((hWL' axis).trans hLo)
  have hMortHi : W.upper movie = finish := (congrArg W.upper hAxis).symm.trans ((hWU' axis).trans hUP)
  have hWGeom : ScheduledRunReserve A B W movie normal bottom top (bound + 2 * basePadding + (M : ℕ)) band := by
    refine ⟨?_, ?_, ⟨hMortLo, hMortHi⟩, ⟨hMortLo.symm ▸ hBandL, hMortHi.symm ▸ hBandU⟩,
      ⟨hWL, hWU⟩, ?_⟩
    · intro j
      obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove normal j
      · subst j
        simpa only [hWL, hWU] using hGeom.nested normal
      · simpa only [hWL' k, hWU' k] using hENest k
    · intro j
      obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove normal j
      · subst j
        rw [hWL, hWU]
        exact ⟨le_rfl, (hGeom.nested normal).2.1, le_rfl⟩
      · simpa only [hWL' k, hWU' k] using hHNest k
    · intro j hj hj'
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj'
      rw [hWL' k, hWU' k]
      exact hWidth k (fun he => hj ((congrArg normal.succAbove he).trans hAxis))
  have hWPer (j : Fin 4) (hj : j ≠ movie) : (M : ℤ) ∣ W.upper j - W.lower j := by
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove normal j
    · subst j
      rw [hWL, hWU]
      exact hGeom.side_condition.1
    · rw [hWL' k, hWU' k]
      exact hPer k (fun he => hj ((congrArg normal.succAbove he).trans hAxis))
  let F : ScheduledRunFootprint A B movie normal M bottom top (bound + 2 * basePadding + (M : ℕ)) band :=
    ⟨W, hWGeom, hWPer⟩
  have hERead : projectedLatticeBox F.reserve normal = E := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · exact hWL' j
    · exact hWU' j
  refine ⟨F, axis, hAxis, ?_⟩
  rw [hERead]
  refine ⟨hHNest, hBdy, hSpace, ?_⟩
  rw [hHhi, hUP]
  exact hAfter

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_scheduledUpperRunFootprint_p2mProof_efd1c65f2f81 := @ContinuousRectangleTilings.exists_scheduledUpperRunFootprint_p2mProof_efd1c65f2f81
