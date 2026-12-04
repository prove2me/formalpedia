-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_auxiliaryPrimitiveUpperRetiling_threshold_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:33:17.186232+00:00
-- url     : https://prove2.me/submissions/6f2fde10-6713-42a4-903c-6dc36ef26b0d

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Theorems.hex_fb.hex_8a.Thm_ContinuousRectangleTilings_exists_networkPrefixUpperResidueWindow

/-!
# Positive pieces of the network prefix converter

The network and room cells use two periodic base sides. The exterior
uses a positive projected tiling through the whole periodic height.
All overlays preserve the literal prefix, tail, and export sets.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings











private theorem networkPrefix_periodicMarginShell_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) :
    ∃ C : ℕ, ∀ (D Q : HalfOpenLatticeBox 3), Q.IsNestedIn D →
      (∀ j, (C : ℤ) ≤ Q.upper j - Q.lower j) →
      (∀ j, Q.lower j = D.lower j ∨
        ((C : ℤ) ≤ Q.lower j - D.lower j ∧ (M : ℤ) ∣ Q.lower j - D.lower j)) →
      (∀ j, Q.upper j = D.upper j ∨
        ((C : ℤ) ≤ D.upper j - Q.upper j ∧ (M : ℤ) ∣ D.upper j - Q.upper j)) →
      FiniteRegionTiling P (D.finsetCells \ Q.finsetCells) := by
  obtain ⟨C, hFill⟩ := hP.exists_periodicAxisBoxTiling_threshold_three M hM
  refine ⟨C, fun D Q hNest hQ hlo hhi => ?_⟩
  have hD (j : Fin 3) : (C : ℤ) ≤ D.upper j - D.lower j := by
    have h := hNest j
    have hw := hQ j
    omega
  apply finiteRegionTiling_shell_of_slabs hNest
  intro j side
  let B := shellSlab D Q j side
  have hNormal : B.upper j - B.lower j = 0 ∨
      ((C : ℤ) ≤ B.upper j - B.lower j ∧ (M : ℤ) ∣ B.upper j - B.lower j) := by
    dsimp only [B]
    rw [shellSlab_normal_width]
    cases side
    · exact (hlo j).imp (fun h => sub_eq_zero.mpr h) id
    · exact (hhi j).imp (fun h => sub_eq_zero.mpr h.symm) id
  rcases hNormal with hZero | ⟨hFat, hPeriod⟩
  · have hEmpty : B.finsetCells = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have h := (B.mem_finsetCells_iff u).mp hu j
      omega
    change FiniteRegionTiling P B.finsetCells
    rw [hEmpty]
    exact FiniteRegionTiling.empty P
  · apply hFill B _ ⟨j, hPeriod⟩
    intro k
    by_cases he : k = j
    · subst k
      exact hFat
    · dsimp only [B]
      rw [shellSlab_transverse_width D Q he side]
      split
      · exact hQ k
      · exact hD k

/-- A prepared residue window touching the upper transport face can be
left as one literal port. Its transverse shell fills by projected
original rectangles, then lifts through its whole periodic support. -/
theorem TwoAxisCondition.exists_networkPrefixUpperWindow_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) :
    ∃ C : ℕ, 0 < C ∧ ∀ (normal : Fin 4) (transport : Fin 3)
      (D Q : HalfOpenLatticeBox 3) (s : ℤ) (L : ℕ),
      M ∣ L → Q.IsNestedIn D → Q.upper transport = D.upper transport →
      (∀ j, (C : ℤ) ≤ Q.upper j - Q.lower j) →
      (∀ j, Q.lower j = D.lower j ∨
        ((C : ℤ) ≤ Q.lower j - D.lower j ∧ (M : ℤ) ∣ Q.lower j - D.lower j)) →
      (∀ j, Q.upper j = D.upper j ∨
        ((C : ℤ) ≤ D.upper j - Q.upper j ∧ (M : ℤ) ∣ D.upper j - Q.upper j)) →
      let full := extrudedRegion normal s L D.finsetCells
      let port := extrudedRegion normal s L Q.finsetCells
      port ⊆ full ∧ FiniteRegionTiling P (full \ port) ∧
      finiteRegionCharge P port = finiteRegionCharge P full ∧
      (extrudedBox normal s L Q).upper (normal.succAbove transport) = D.upper transport := by
  classical
  have hf (normal : Fin 4) :=
    networkPrefix_periodicMarginShell_three (hP.deleteAxisPalette normal) M (by
      intro R hR j
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
      exact hM S hS (normal.succAbove j))
  choose cut hFill using hf
  let C := Finset.univ.sup cut + 1
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro normal transport D Q s L hL hNest hTop hQ hlo hhi
  let full := extrudedRegion normal s L D.finsetCells
  let port := extrudedRegion normal s L Q.finsetCells
  have hc : (cut normal : ℤ) ≤ C :=
    Int.ofNat_le.mpr ((Finset.le_sup (f := cut) (Finset.mem_univ normal)).trans (Nat.le_add_right _ _))
  have hp : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P normal)
      (D.finsetCells \ Q.finsetCells) :=
    hFill normal D Q hNest (fun j => hc.trans (hQ j))
      (fun j => (hlo j).imp_right (fun h => ⟨hc.trans h.1, h.2⟩))
      (fun j => (hhi j).imp_right (fun h => ⟨hc.trans h.1, h.2⟩))
  have he : full \ port = extrudedRegion normal s L (D.finsetCells \ Q.finsetCells) := by
    ext u
    simp only [full, port, Finset.mem_sdiff, mem_extrudedRegion]
    tauto
  have hSub : port ⊆ full := by
    intro u hu
    obtain ⟨hl, hh, hq⟩ := (mem_extrudedRegion _ _ _ _ u).mp hu
    exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hl, hh, hNest.finsetCells_subset hq⟩
  have hTile : FiniteRegionTiling P (full \ port) := he.symm ▸
    hp.extruded normal s L (fun R hR => (hM R hR normal).trans hL)
  have hq := finiteRegionCharge_sdiff_of_subset P full port hSub
  rw [hTile.charge_eq_zero] at hq
  exact ⟨hSub, hTile, (sub_eq_zero.mp hq.symm).symm, by simpa only [extrudedBox_transverse_upper] using hTop⟩



/-- Original tiles fill a one-periodic-side primitive up to a bounded
rectangular port on its literal top face, at any permitted lateral
window. The extrusion preserves the primitive's entire periodic support. -/
theorem TwoAxisCondition.exists_networkPrefixUpperPort_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (normal : Fin 4) (transport : Fin 3)
      (D : HalfOpenLatticeBox 3) (gap : Fin 3 → ℤ) (s : ℤ) (L : ℕ),
      (M : ℕ) ∣ L → 2 * (C : ℤ) + (M : ℤ) ≤ D.upper transport - D.lower transport →
      (∀ j ≠ transport, (C : ℤ) ≤ gap j ∧ (M : ℤ) ∣ gap j ∧
        gap j + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j) →
      ∃ Q : HalfOpenLatticeBox 3, Q.IsNestedIn D ∧ Q.upper transport = D.upper transport ∧
        (∀ j, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        (∀ j ≠ transport, Q.lower j - D.lower j = gap j) ∧
        let full := extrudedRegion normal s L D.finsetCells
        let port := extrudedRegion normal s L Q.finsetCells
        port ⊆ full ∧ FiniteRegionTiling P (full \ port) ∧
        finiteRegionCharge P port = finiteRegionCharge P full := by
  obtain ⟨C, hC, hFill⟩ := hP.exists_networkPrefixUpperWindow_threshold_four M hM
  refine ⟨C, hC, fun normal transport D gap s L hL hTop hGap => ?_⟩
  obtain ⟨Q, hNest, hEnd, hW, hLo, hHi⟩ := exists_networkPrefixUpperResidueWindow M C transport D gap hTop hGap
  have hRight (j : Fin 3) : Q.upper j = D.upper j ∨
      ((C : ℤ) ≤ D.upper j - Q.upper j ∧ (M : ℤ) ∣ D.upper j - Q.upper j) := by
    by_cases he : j = transport
    · exact Or.inl (he.symm ▸ hEnd)
    · exact Or.inr (hHi j he).2
  obtain ⟨hSub, hTile, hCharge, _⟩ := hFill normal transport D Q s L hL hNest hEnd
    (fun j => (hW j).1) (fun j => Or.inr (hLo j)) hRight
  exact ⟨Q, hNest, hEnd, hW, (fun j hj => (hHi j hj).1), hSub, hTile, hCharge⟩







end ContinuousRectangleTilings

/-!
# The auxiliary palette for upper base bands

Every auxiliary bar has one original-period side. The other two sides
are picked independently from two coprime lengths. Its charge ideal is
the original-period rod ideal, and every coordinate projection is positive
on sufficiently large rectangles.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators























































open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages



set_option maxHeartbeats 600000 in
/-- Retile the extrusion of an actual positive primitive by originals
up to a bounded rectangular export on the upper movie face. The export
retains the entire literal support along the primitive's periodic axis. -/
theorem TwoAxisCondition.exists_auxiliaryPrimitiveUpperRetiling_threshold_four_p2mProof_d91f50b8e708 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ (B : HalfOpenLatticeBox 3) (normal : Fin 3)
      (movie : Fin 4) (start : ℤ) (height : ℕ),
      AuxiliaryPeriodicPrimitive M minimum B normal → minimum ≤ height →
      ∃ Q : HalfOpenLatticeBox 4,
        let support := movie.succAbove normal
        let full := extrudedRegion movie start height B.finsetCells
        Q.lower support = B.lower normal ∧ Q.upper support = B.upper normal ∧
        Q.upper movie = start + (height : ℤ) ∧
        (∀ j ≠ support, 0 < Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j ≤ (minimum : ℤ)) ∧
        Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells) ∧
        finiteRegionCharge P Q.finsetCells = finiteRegionCharge P full := by
  obtain ⟨C, hC, hFill⟩ := hP.exists_networkPrefixUpperPort_threshold_four M hM
  let minimum := 3 * C + 2 * (M : ℕ)
  refine ⟨minimum, by dsimp [minimum]; omega, ?_⟩
  intro B normal movie start height hB hHeight
  let support := movie.succAbove normal
  let D4 := extrudedBox movie start height B
  let D : HalfOpenLatticeBox 3 := ⟨Fin.removeNth support D4.lower, Fin.removeNth support D4.upper⟩
  let L := (B.upper normal - B.lower normal).toNat
  let s := B.lower normal
  have hLen : (L : ℤ) = B.upper normal - B.lower normal :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hB.supportPositive.le)
  have hLength : (M : ℕ) ∣ L := Int.natCast_dvd_natCast.mp (by rw [hLen]; exact hB.supportPeriod)
  obtain ⟨transport, hAxis⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne movie normal).symm
  change support.succAbove transport = movie at hAxis
  have hTop : D.upper transport = start + (height : ℤ) := by
    change D4.upper (support.succAbove transport) = _
    rw [hAxis, extrudedBox_normal_upper]
  have hBot : D.lower transport = start := by
    change D4.lower (support.succAbove transport) = _
    rw [hAxis, extrudedBox_normal_lower]
  have hMin : (minimum : ℤ) = 3 * (C : ℤ) + 2 * ((M : ℕ) : ℤ) := by
    simp [minimum]
  have hFit : 2 * (C : ℤ) + (M : ℤ) ≤ D.upper transport - D.lower transport := by
    rw [hTop, hBot, add_sub_cancel_left]
    have h := Int.ofNat_le.mpr hHeight
    omega
  let gap := roundUpMultiple M (C : ℤ)
  obtain ⟨hGapDiv, hGapLo, hGapHi⟩ := roundUpMultiple_spec M.pos (C : ℤ)
  change (M : ℤ) ∣ gap at hGapDiv
  change (C : ℤ) ≤ gap at hGapLo
  change gap < (C : ℤ) + (M : ℤ) at hGapHi
  have hMargins (j : Fin 3) (hj : j ≠ transport) :
      (C : ℤ) ≤ gap ∧ (M : ℤ) ∣ gap ∧
        gap + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j := by
    have hne : support.succAbove j ≠ movie := by
      rw [← hAxis]
      exact fun he => hj (Fin.succAbove_right_injective he)
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
    have hkn : k ≠ normal := by
      intro he
      subst k
      exact (Fin.succAbove_ne support j) hk.symm
    have hf := hB.transverseFat k hkn
    refine ⟨hGapLo, hGapDiv, ?_⟩
    change gap + 2 * (C : ℤ) + (M : ℤ) ≤ D4.upper (support.succAbove j) - D4.lower (support.succAbove j)
    rw [← hk, extrudedBox_transverse_upper, extrudedBox_transverse_lower]
    omega
  have hCover : extrudedBox support s L D = D4 := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · by_cases hj : j = support
      · subst j
        rw [extrudedBox_normal_lower]
        exact (extrudedBox_transverse_lower movie start height B normal).symm
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [extrudedBox_transverse_lower]
        rfl
    · by_cases hj : j = support
      · subst j
        rw [extrudedBox_normal_upper]
        rw [show D4.upper support = B.upper normal from extrudedBox_transverse_upper movie start height B normal]
        dsimp only [s]
        omega
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [extrudedBox_transverse_upper]
        rfl
  obtain ⟨Q, _, hEnd, hWidth, _, hSub, hTile, hCharge⟩ :=
    hFill support transport D (fun _ => gap) s L hLength hFit hMargins
  have hFull : extrudedRegion support s L D.finsetCells = extrudedRegion movie start height B.finsetCells := by
    rw [extrudedRegion_box, extrudedRegion_box, hCover]
  rw [hFull, extrudedRegion_box support s L Q] at hSub hTile hCharge
  refine ⟨extrudedBox support s L Q, extrudedBox_normal_lower _ _ _ _, ?_, ?_, ?_, hSub, hTile, hCharge⟩
  · rw [extrudedBox_normal_upper]
    dsimp only [s]
    omega
  · rw [← hAxis, extrudedBox_transverse_upper, hEnd, hTop]
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
    obtain ⟨hlo, hhi⟩ := hWidth k
    have hc := Int.ofNat_lt.mpr hC
    omega





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_auxiliaryPrimitiveUpperRetiling_threshold_four_p2mProof_d91f50b8e708 := @ContinuousRectangleTilings.TwoAxisCondition.exists_auxiliaryPrimitiveUpperRetiling_threshold_four_p2mProof_d91f50b8e708
