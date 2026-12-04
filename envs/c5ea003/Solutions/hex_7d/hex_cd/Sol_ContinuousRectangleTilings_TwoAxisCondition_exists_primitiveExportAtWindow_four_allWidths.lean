-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_primitiveExportAtWindow_four_allWidths
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:56:05.833958+00:00
-- url     : https://prove2.me/submissions/26fff432-1d2d-4c2c-aa73-4c315b07b95b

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
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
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
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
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











end ContinuousRectangleTilings

/-! Protected literal ports above a prescribed transverse width. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_networkPrefixUpperPort_threshold_four_allWidths {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ C : ℕ, cutoff ≤ C → ∀ (normal : Fin 4) (transport : Fin 3)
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
  obtain ⟨cutoff, hCutoff, hFill⟩ := hP.exists_networkPrefixUpperWindow_threshold_four M hM
  refine ⟨cutoff, hCutoff, ?_⟩
  intro C hCut normal transport D gap s L hL hTop hGap
  have hLe : (cutoff : ℤ) ≤ (C : ℤ) := Int.ofNat_le.mpr hCut
  obtain ⟨Q, hNest, hEnd, hW, hLo, hHi⟩ := exists_networkPrefixUpperResidueWindow M C transport D gap hTop hGap
  have hRight (j : Fin 3) : Q.upper j = D.upper j ∨
      ((C : ℤ) ≤ D.upper j - Q.upper j ∧ (M : ℤ) ∣ D.upper j - Q.upper j) := by
    by_cases he : j = transport
    · exact Or.inl (he.symm ▸ hEnd)
    · exact Or.inr (hHi j he).2
  obtain ⟨hSub, hTile, hCharge, _⟩ := hFill normal transport D Q s L hL hNest hEnd
    (fun j => hLe.trans (hW j).1)
    (fun j => Or.inr ⟨hLe.trans (hLo j).1, (hLo j).2⟩)
    (fun j => (hRight j).imp_right (fun h => ⟨hLe.trans h.1, h.2⟩))
  exact ⟨Q, hNest, hEnd, hW, (fun j hj => (hHi j hj).1), hSub, hTile, hCharge⟩



theorem TwoAxisCondition.exists_primitiveExportAtWindow_four_allWidths_p2mProof_a62632e032fa {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ C : ℕ, cutoff ≤ C → ∀ (B : HalfOpenLatticeBox 3) (normal : Fin 3) (movie : Fin 4)
      (start : ℤ) (height : ℕ) (gap : Fin 3 → ℤ),
      B.lower normal ≤ B.upper normal → ((M : ℕ) : ℤ) ∣ B.upper normal - B.lower normal →
      2 * C + (M : ℕ) ≤ height →
      (∀ j ≠ normal, (C : ℤ) ≤ gap j ∧ ((M : ℕ) : ℤ) ∣ gap j ∧
        gap j + 2 * (C : ℤ) + ((M : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
      ∃ Q : HalfOpenLatticeBox 4,
        let support := movie.succAbove normal
        let full := extrudedRegion movie start height B.finsetCells
        Q.lower support = B.lower normal ∧ Q.upper support = B.upper normal ∧
        Q.upper movie = start + (height : ℤ) ∧
        (∀ j ≠ normal, Q.lower (movie.succAbove j) - B.lower j = gap j) ∧
        (∀ j ≠ support, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells) ∧
        finiteRegionCharge P Q.finsetCells = finiteRegionCharge P full := by
  obtain ⟨cutoff, hCutoff, fill⟩ := hP.exists_networkPrefixUpperPort_threshold_four_allWidths M hM
  refine ⟨cutoff, hCutoff, ?_⟩
  intro C hCut B normal movie start height gap hOrdered hPeriod hTime hGap
  let support := movie.succAbove normal
  let W := extrudedBox movie start height B
  let D := projectedLatticeBox W support
  let len := (B.upper normal - B.lower normal).toNat
  have hLen : (len : ℤ) = B.upper normal - B.lower normal := Int.toNat_of_nonneg (sub_nonneg.mpr hOrdered)
  have hLDiv : (M : ℕ) ∣ len := Int.natCast_dvd_natCast.mp (by rw [hLen]; exact hPeriod)
  have hSupport : support ≠ movie := Fin.succAbove_ne movie normal
  obtain ⟨transport, hTransport⟩ := Fin.exists_succAbove_eq hSupport.symm
  have hLoT : D.lower transport = start := by
    change W.lower (support.succAbove transport) = _
    rw [hTransport, extrudedBox_normal_lower]
  have hHiT : D.upper transport = start + (height : ℤ) := by
    change W.upper (support.succAbove transport) = _
    rw [hTransport, extrudedBox_normal_upper]
  have hRead (j : Fin 3) (hj : support.succAbove j ≠ movie) :
      ∃ k : Fin 3, movie.succAbove k = support.succAbove j := Fin.exists_succAbove_eq hj
  let gap' (j : Fin 3) := if hj : support.succAbove j ≠ movie then gap ((hRead j hj).choose) else 0
  have hGap' (j : Fin 3) (hj : j ≠ transport) :
      (C : ℤ) ≤ gap' j ∧ (M : ℤ) ∣ gap' j ∧ gap' j + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j := by
    have he : support.succAbove j ≠ movie := fun h => hj (Fin.succAbove_right_injective (h.trans hTransport.symm))
    let k := (hRead j he).choose
    have hk : movie.succAbove k = support.succAbove j := (hRead j he).choose_spec
    have hkn : k ≠ normal := fun h => Fin.succAbove_ne support j (hk.symm.trans (congrArg movie.succAbove h))
    unfold gap'
    rw [dif_pos he]
    have hUpper : D.upper j = B.upper k := by
      change W.upper (support.succAbove j) = _
      rw [← hk, extrudedBox_transverse_upper]
    have hLower : D.lower j = B.lower k := by
      change W.lower (support.succAbove j) = _
      rw [← hk, extrudedBox_transverse_lower]
    change (C : ℤ) ≤ gap k ∧ (M : ℤ) ∣ gap k ∧
      gap k + 2 * (C : ℤ) + (M : ℤ) ≤ D.upper j - D.lower j
    rw [hUpper, hLower]
    exact hGap k hkn
  have hRoom : 2 * (C : ℤ) + (M : ℤ) ≤ D.upper transport - D.lower transport := by
    rw [hHiT, hLoT, add_sub_cancel_left]
    exact_mod_cast hTime
  obtain ⟨U, _, hEnd, hSize, hGapOut, hInside, hTile, hCharge⟩ :=
    fill C hCut support transport D gap' (B.lower normal) len hLDiv hRoom hGap'
  let Q := extrudedBox support (B.lower normal) len U
  have hCover : extrudedBox support (B.lower normal) len D = W := by
    apply extrudedBox_projected_eq_of_normal_endpoints
    · exact extrudedBox_transverse_lower movie start height B normal
    · rw [show W.upper support = B.upper normal from extrudedBox_transverse_upper movie start height B normal, hLen]
      omega
  have hFull : extrudedRegion support (B.lower normal) len D.finsetCells = extrudedRegion movie start height B.finsetCells := by
    rw [extrudedRegion_box, extrudedRegion_box, hCover]
  rw [hFull, extrudedRegion_box support (B.lower normal) len U] at hInside hTile hCharge
  refine ⟨Q, extrudedBox_normal_lower _ _ _ _, ?_, ?_, ?_, ?_, hInside, hTile, hCharge⟩
  · rw [extrudedBox_normal_upper, hLen]
    omega
  · rw [← hTransport, extrudedBox_transverse_upper, hEnd, hHiT]
  · intro k hk
    have hNot : movie.succAbove k ≠ support := fun h => hk (Fin.succAbove_right_injective h)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hNot
    have ht : j ≠ transport := by
      intro h
      subst j
      exact Fin.succAbove_ne movie k (hj.symm.trans hTransport)
    have he : support.succAbove j ≠ movie := hj ▸ Fin.succAbove_ne movie k
    have hChoice : (hRead j he).choose = k :=
      Fin.succAbove_right_injective ((hRead j he).choose_spec.trans hj)
    have hOut := hGapOut j ht
    dsimp only [gap'] at hOut
    rw [dif_pos he, hChoice] at hOut
    change U.lower j - W.lower (support.succAbove j) = gap k at hOut
    rw [hj, extrudedBox_transverse_lower] at hOut
    rw [← hj, extrudedBox_transverse_lower]
    exact hOut
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
    exact hSize k







end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_primitiveExportAtWindow_four_allWidths_p2mProof_a62632e032fa := @ContinuousRectangleTilings.TwoAxisCondition.exists_primitiveExportAtWindow_four_allWidths_p2mProof_a62632e032fa
