-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_upper_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:03:59.381061+00:00
-- url     : https://prove2.me/submissions/f70aa42e-031c-4053-82fc-530f580243bc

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
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_67.hex_58.Def_RectangleTilingsContractionFreeRunFrames
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_6c.hex_96.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_wallProtectedLongRunWrapper_four
import Theorems.hex_50.hex_58.Thm_ContinuousRectangleTilings_exists_longHoleEnclosure_separate_padding

/-! Fit and fill an original admissible base run at its literal event cut. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

/-- The movie padding is fixed before horizontal clearance or bounded
side lengths. The wrapper occupies the actual run support and a
prescribed event interval. All three of its base widths are periodic. -/
theorem TwoAxisCondition.exists_upper_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance_p2mProof_044639c69cae {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      threshold ≤ (M : ℕ) → ∀ floor : ℕ, ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
      ∀ gapFloor : ℕ, ∃ padding : ℕ,
      ∀ basePadding margin bound clearance : ℕ, padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
      ∀ (ambient hole : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible ambient hole movie (M : ℕ) minimum bound clearance (.baseRun normal hne) →
      (∀ j ≠ normal, j ≠ movie → (bound : ℤ) < ambient.upper j - ambient.lower j) →
      ∀ (start finish : ℤ),
      ambient.lower movie ≤ start →
      (start = hole.lower movie ∨ start + (padding : ℤ) ≤ hole.lower movie) →
      hole.upper movie + (padding : ℤ) ≤ finish → finish ≤ ambient.upper movie →
      ∃ (wrapper : HalfOpenLatticeBox 4) (r : ℕ) (ports : Fin r → HalfOpenLatticeBox 4),
        let reserved := (Finset.univ : Finset (Fin r)).biUnion (fun p => (ports p).finsetCells)
        wrapper.IsNestedIn ambient ∧ hole.IsNestedIn wrapper ∧
        wrapper.lower movie = start ∧ wrapper.upper movie = finish ∧
        wrapper.lower normal = hole.lower normal ∧ wrapper.upper normal = hole.upper normal ∧
        (∀ j ≠ movie, (M : ℤ) ∣ wrapper.upper j - wrapper.lower j) ∧
        (∀ j ≠ movie, j ≠ normal → wrapper.upper j - wrapper.lower j ≤
          ((bound + 2 * basePadding + (M : ℕ) : ℕ) : ℤ)) ∧
        r ≤ K ∧
        (∀ p, (ports p).lower normal = hole.lower normal ∧ (ports p).upper normal = hole.upper normal ∧
          (ports p).upper movie = finish ∧ ∀ j ≠ normal, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
        (∀ p j, j ≠ normal → (ports p).upper j - (ports p).lower j ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (Pairwise fun p q => (ports p).SeparatedBy (ports q) (gapFloor : ℤ)) ∧
        (∀ p j, j ≠ normal → j ≠ movie →
          (gapFloor : ℤ) ≤ (ports p).lower j - ambient.lower j ∧
          (gapFloor : ℤ) ≤ ambient.upper j - (ports p).upper j) ∧
        (∀ p q j, j ≠ normal → j ≠ movie →
          (ports p).upper j - (ports q).lower j ≤ (padding : ℤ)) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint hole.finsetCells reserved ∧ hole.finsetCells ∪ reserved ⊆ wrapper.finsetCells ∧
        FiniteRegionTiling P (wrapper.finsetCells \ (hole.finsetCells ∪ reserved)) := by
  obtain ⟨threshold, hThreshold, compile⟩ := hP.exists_uniform_wallProtectedLongRunWrapper_four normal
  refine ⟨threshold, hThreshold, fun M hM hLarge floor => ?_⟩
  obtain ⟨minimum, a, K, hMin, hFloor, hA, compile⟩ := compile M hM hLarge floor
  refine ⟨minimum, a, K, hMin, hFloor, hA, fun gapFloor => ?_⟩
  obtain ⟨room, gap, hFloorGap, compile⟩ := compile gapFloor
  let depth := a * (M : ℕ) + gap
  let padding := max room (max gap depth)
  have hRoom : (room : ℤ) ≤ (padding : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
  have hGap : (gap : ℤ) ≤ (padding : ℤ) := Int.ofNat_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have hDepth : (depth : ℤ) ≤ (padding : ℤ) := Int.ofNat_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨padding, ?_⟩
  intro basePadding margin bound clearance hBasePad hGlobal ambient hole hAdmiss hWide start finish
    hStart hStartPad hFinishPad hFinish
  obtain ⟨axis, hAxis⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
  let period : Fin 3 := if axis = 0 then 1 else 0
  have hPeriodAxis : period ≠ axis := by dsimp only [period]; split <;> grind
  let A := projectedLatticeBox ambient normal
  let F := projectedLatticeBox hole normal
  have hTrans (j : Fin 3) (hj : j ≠ axis) : normal.succAbove j ≠ movie := by
    intro he
    exact hj (Fin.succAbove_right_injective (he.trans hAxis.symm))
  have hAbound (j : Fin 3) : F.upper j - F.lower j ≤ (bound : ℤ) :=
    hAdmiss.side_condition.2 (normal.succAbove j) (Fin.succAbove_ne _ _)
  have hAwide (j : Fin 3) (hj : j ≠ axis) : (bound : ℤ) < A.upper j - A.lower j :=
    hWide _ (Fin.succAbove_ne _ _) (hTrans j hj)
  have hAbdy (j : Fin 3) (hj : j ≠ axis) :
      (F.lower j = A.lower j ∨ ((basePadding + (M : ℕ) + margin : ℕ) : ℤ) ≤ F.lower j - A.lower j) ∧
      (F.upper j = A.upper j ∨ ((basePadding + (M : ℕ) + margin : ℕ) : ℤ) ≤ A.upper j - F.upper j) := by
    have h := hAdmiss.boundary_gaps (normal.succAbove j)
    simp only [DirectionalHoleKind.requiredGap.eq_def, if_neg (hTrans j hj),
      if_neg (Fin.succAbove_ne _ _)] at h
    exact ⟨h.1.imp id (fun hc => (Int.ofNat_le.mpr hGlobal).trans hc),
      h.2.imp id (fun hc => (Int.ofNat_le.mpr hGlobal).trans hc)⟩
  have hAlo : A.lower axis = ambient.lower movie := congrArg ambient.lower hAxis
  have hFLo : F.lower axis = hole.lower movie := congrArg hole.lower hAxis
  have hAhi : A.upper axis = ambient.upper movie := congrArg ambient.upper hAxis
  have hFHi : F.upper axis = hole.upper movie := congrArg hole.upper hAxis
  obtain ⟨E, hENest, hFNest, hLo, hUp, hPer, hWidth, hBdy, hSpace⟩ :=
    exists_longHoleEnclosure_separate_padding A F axis M basePadding padding margin bound start finish
      (fun j => hAdmiss.nested (normal.succAbove j)) hAbound hAwide hAbdy
      (by simpa only [hAlo, hFLo] using And.intro hStart hStartPad)
      (by simpa only [hAhi, hFHi] using And.intro hFinishPad hFinish)
  have hMargin (j : Fin 3) : padding ≤ if j = axis then padding else basePadding := by
    split <;> first | exact le_rfl | exact hBasePad
  have hBdy' (j : Fin 3) :
      (F.lower j = E.lower j ∨ (gap : ℤ) ≤ F.lower j - E.lower j) ∧
      (F.upper j = E.upper j ∨ (gap : ℤ) ≤ E.upper j - F.upper j) := by
    obtain ⟨hl, hu⟩ := hBdy j
    have hp := hGap.trans (Int.ofNat_le.mpr (hMargin j))
    exact ⟨hl.imp id (fun h => hp.trans h), hu.imp id (fun h => hp.trans h)⟩
  let len := (hole.upper normal - hole.lower normal).toNat
  have hNormal := hAdmiss.minimum_width normal
  have hLength : (len : ℤ) = hole.upper normal - hole.lower normal :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg minimum).trans hNormal)
  have hLen : 0 < len := by
    have hm : (0 : ℤ) < minimum := by exact_mod_cast hMin
    omega
  have hLPeriod : (M : ℕ) ∣ len := by
    have hh : (M : ℤ) ∣ (len : ℤ) := hLength.symm ▸ hAdmiss.side_condition.1
    exact_mod_cast hh
  obtain ⟨r, ports, hR, hPort, hPortBound, hWall, hProtected, hSpread, hPair, hDis, hSub, hFill⟩ :=
    compile A E F period axis hENest hFNest (fun j => hAdmiss.minimum_width (normal.succAbove j))
      (fun j => (hRoom.trans (Int.ofNat_le.mpr (hMargin j))).trans (hSpace j))
      (hPer period hPeriodAxis) hBdy' (by rw [hFHi, hUp]; omega) (hole.lower normal) len hLen hLPeriod
  let W := extrudedBox normal (hole.lower normal) len E
  have hEnd : hole.upper normal = hole.lower normal + (len : ℤ) := by omega
  have hExact : extrudedBox normal (hole.lower normal) len F = hole :=
    extrudedBox_projected_eq_of_normal_endpoints hole normal (hole.lower normal) len rfl hEnd
  have hWL : W.lower normal = hole.lower normal := extrudedBox_normal_lower _ _ _ _
  have hWU : W.upper normal = hole.upper normal := (extrudedBox_normal_upper _ _ _ _).trans hEnd.symm
  have hWL' (j : Fin 3) : W.lower (normal.succAbove j) = E.lower j := extrudedBox_transverse_lower _ _ _ _ _
  have hWU' (j : Fin 3) : W.upper (normal.succAbove j) = E.upper j := extrudedBox_transverse_upper _ _ _ _ _
  have hHoleCells : extrudedRegion normal (hole.lower normal) len F.finsetCells = hole.finsetCells := by
    rw [extrudedRegion_box, hExact]
  have hWrapperCells : extrudedRegion normal (hole.lower normal) len E.finsetCells = W.finsetCells :=
    extrudedRegion_box _ _ _ _
  rw [hHoleCells] at hDis
  rw [hHoleCells, hWrapperCells] at hSub hFill
  refine ⟨W, r, ports, ?_, ?_, ?_, ?_, hWL, hWU, ?_, ?_, hR, ?_, ?_, hProtected, ?_, ?_, hPair, hDis, hSub, hFill⟩
  · intro j
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove normal j
    · subst j
      simpa only [hWL, hWU] using hAdmiss.nested normal
    · simpa only [hWL' k, hWU' k] using hENest k
  · intro j
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove normal j
    · subst j
      exact ⟨hWL.le, (hAdmiss.nested normal).2.1, hWU.ge⟩
    · simpa only [hWL' k, hWU' k] using hFNest k
  · rw [← hAxis, hWL' axis, hLo]
  · rw [← hAxis, hWU' axis, hUp]
  · intro j hj
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove normal j
    · subst j
      rw [hWL, hWU]
      exact hAdmiss.side_condition.1
    · rw [hWL' k, hWU' k]
      exact hPer k (fun h => hj ((congrArg normal.succAbove h).trans hAxis))
  · intro j hj hj'
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj'
    rw [hWL' k, hWU' k]
    exact hWidth k (fun h => hj ((congrArg normal.succAbove h).trans hAxis))
  · intro p
    have h := hPort p
    exact ⟨h.1, h.2.1.trans hEnd.symm, hAxis ▸ (h.2.2.1.trans hUp), h.2.2.2⟩
  · intro p j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact hPortBound p k
  · intro p j hj hm
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    have hNe : k ≠ axis := fun h => hm ((congrArg normal.succAbove h).trans hAxis)
    have hGapSize : (gapFloor : ℤ) ≤ ((a * (M : ℕ) + 2 * gap : ℕ) : ℤ) := by
      exact_mod_cast (show gapFloor ≤ a * (M : ℕ) + 2 * gap by omega)
    exact ⟨hGapSize.trans (hWall p k hNe).1, hGapSize.trans (hWall p k hNe).2⟩
  · intro p q j hj hm
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    have hNe : k ≠ axis := fun h => hm ((congrArg normal.succAbove h).trans hAxis)
    exact (hSpread p q k hNe).trans hRoom





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_upper_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance_p2mProof_044639c69cae := @ContinuousRectangleTilings.TwoAxisCondition.exists_upper_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance_p2mProof_044639c69cae
