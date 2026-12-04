-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern.exists_shoulderTemplate
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:19:17.05357+00:00
-- url     : https://prove2.me/submissions/9c29d753-9436-49bb-b0c3-3ca88ac156c8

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
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_6b.hex_e5.Def_RectangleTilingsCapRoomTemplate
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Theorems.hex_c6.hex_d3.Thm_ContinuousRectangleTilings_exists_extendingDiagonalCapShoulder

/-! Put the excess width of a room into a finite set of periodic interior jumps. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators











/-- A literal room interval can avoid every old cut while retaining any prescribed width. -/
theorem exists_capRoom_cutFreeInterval (levels : Finset ℤ) (N span : ℕ) (hCount : levels.card ≤ N)
    (low high : ℤ) (hWidth : ((endpointAvoidanceWidth N 1 span + 2 * span : ℕ) : ℤ) ≤ high - low) :
    ∃ a b : ℤ, low ≤ a ∧ b ≤ high ∧ b - a = (2 * (span : ℤ)) ∧
      ∀ z ∈ levels, z < a ∨ b < z := by
  obtain ⟨c, hl, hu, _, hAvoid⟩ := exists_residueCorrect_avoiding_endpoints levels N 1 span
    (low + (span : ℤ)) 0 hCount (by decide)
  push_cast at hWidth
  refine ⟨c - (span : ℤ), c + (span : ℤ), by omega, by omega, by omega, ?_⟩
  intro z hz
  have h := hAvoid z hz
  rcases (lt_abs.mp h) with h | h <;> omega

end ContinuousRectangleTilings

end

/-! Make a bounded template of the marked room with enough slack for the real shoulders. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings





theorem exists_capRoomTemplate (M : ℕ+) (keep N expansion : ℕ) (hKeep : 0 < keep)
    (levels : Fin 3 → Finset ℤ) (hCount : ∀ j, (levels j).card ≤ N) (room : HalfOpenLatticeBox 3)
    (hRoom : ∀ j, (capRoomTemplateWidth (M : ℕ) keep N expansion : ℤ) ≤ room.upper j - room.lower j) :
    ∃ low high : Site 3, ∃ C : ∀ j, FiniteCutCompression (insert (low j) (insert (high j) (levels j))) M keep,
    let selected : HalfOpenLatticeBox 3 := ⟨low, high⟩
    let comp := compressCutBox C selected
    selected.IsNestedIn room ∧
    (∀ j, (keep : ℤ) ≤ comp.upper j - comp.lower j) ∧
    (∀ j z, z ∈ levels j → (C j).compressed z ≤ comp.lower j ∨ comp.upper j ≤ (C j).compressed z) ∧
    (∀ j, (C j).stretch (comp.lower j) = low j ∧ (C j).stretch (comp.upper j) = high j) ∧
    (∀ j, (expansion : ℤ) ≤ high j - low j - (comp.upper j - comp.lower j)) := by
  let span := capRoomTemplateSpan (M : ℕ) keep N expansion
  have get (j : Fin 3) := exists_capRoom_cutFreeInterval (levels j) N span (hCount j)
    (room.lower j) (room.upper j) (hRoom j)
  choose low high hL hH hSpan hFree using get
  let L (j : Fin 3) := insert (low j) (insert (high j) (levels j))
  let C (j : Fin 3) := Classical.choice (exists_finiteCutCompression (L j) M keep hKeep)
  let selected : HalfOpenLatticeBox 3 := ⟨low, high⟩
  let comp := compressCutBox C selected
  have hLo (j : Fin 3) : low j ∈ L j := Finset.mem_insert_self _ _
  have hHi (j : Fin 3) : high j ∈ L j := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hSize (j : Fin 3) : (L j).card ≤ N + 2 := by
    have h := (Finset.card_insert_le (a := low j) (s := insert (high j) (levels j)))
    have h' := (Finset.card_insert_le (a := high j) (s := levels j))
    have hc := hCount j
    change (L j).card ≤ _ at h
    omega
  have hS : (keep : ℤ) + (expansion : ℤ) + ((M : ℕ) : ℤ) + (N + 2 : ℤ) * ((keep : ℤ) + (M : ℤ)) = span := by
    dsimp only [span, capRoomTemplateSpan]
    push_cast
    ring
  have hWide (j : Fin 3) : (keep : ℤ) ≤ high j - low j := by
    have hs := hSpan j
    have hNat : keep ≤ span := by dsimp only [span, capRoomTemplateSpan]; omega
    have h := Int.ofNat_le.mpr hNat
    omega
  have hOrd (j : Fin 3) : low j ≤ high j := by
    have h := hWide j
    have hN := Int.natCast_nonneg keep
    omega
  refine ⟨low, high, C, (fun j => ⟨hL j, hOrd j, hH j⟩), ?_, ?_, ?_, ?_⟩
  · intro j
    exact (le_min le_rfl (hWide j)).trans ((C j).distances _ (hLo j) _ (hHi j)
      (by have h := hWide j; have hn := Int.natCast_nonneg keep; omega)).1
  · intro j z hz
    have hzL : z ∈ L j := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
    rcases hFree j z hz with hl | hu
    · exact Or.inl (((C j).compressed_le_iff hzL (hLo j)).mpr hl.le)
    · exact Or.inr (((C j).compressed_le_iff (hHi j) hzL).mpr hu.le)
  · intro j
    exact ⟨(C j).recovers _ (hLo j), (C j).recovers _ (hHi j)⟩
  · intro j
    have hB : (L j).card * ((keep : ℤ) + (M : ℤ)) ≤ (N + 2 : ℤ) * ((keep : ℤ) + (M : ℤ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hSize j) (by positivity)
    have hl := ((C j).bounded _ (hLo j)).1
    have hu := ((C j).bounded _ (hHi j)).2
    have hs := hSpan j
    change (expansion : ℤ) ≤ high j - low j - ((C j).compressed (high j) - (C j).compressed (low j))
    omega



end ContinuousRectangleTilings

end

/-! The full selected cohort room protects the exact newborn array inside it. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

open scoped BigOperators

/-- The same finite birth array can be placed diagonally in its marked
room before choosing shoulders. Its literal cut height and charge survive. -/
theorem exists_diagonal_relocation
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {input : Finset (Site 3)} {old : HalfOpenLatticeBox 3} {scale oldGap front bound : ℕ}
    (X : PhysicalCohortArrayPattern P M movie input old scale oldGap front bound)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (hScale : Nat.ModEq (M : ℕ) scale 1)
    (room : HalfOpenLatticeBox 3) (gap : ℕ)
    (hRoom : ∀ j, (footprintPackingWidth (M : ℕ) scale gap X.count : ℤ) ≤ room.upper j - room.lower j) :
    ∃ Y : PhysicalCohortArrayPattern P M movie input room scale gap front bound,
      ∃ hCount : Y.count = X.count,
        (∀ p : Fin Y.count,
          (Y.array p).tile = (X.array (Fin.cast hCount p)).tile ∧
          (Y.array p).height = (X.array (Fin.cast hCount p)).height ∧
          ∀ j, (Y.array p).anchor j ≡ (X.array (Fin.cast hCount p)).anchor j [ZMOD (M : ℤ)]) ∧
        (∀ (p q : Fin Y.count), p.val < q.val → ∀ j,
          (arrayFootprint movie (Y.array p) scale).upper j + (gap : ℤ) ≤
            (arrayFootprint movie (Y.array q) scale).lower j) := by
  classical
  obtain ⟨placed, hAtoms, hFit, hOrder, hTile, hCharge⟩ :=
    exists_positiveDiagonalFootprintPlacement M movie hM X.count scale gap hScale room X.array hRoom
  have hPair (p q : Fin X.count) (hne : p ≠ q) :
      (arrayFootprint movie (placed p) scale).SeparatedBy (arrayFootprint movie (placed q) scale) (gap : ℤ) := by
    rcases lt_or_gt_of_ne (fun he : p.val = q.val => hne (Fin.ext he)) with hp | hp
    · exact ⟨0, Or.inl (hOrder p q hp 0)⟩
    · exact ⟨0, Or.inr (hOrder q p hp 0)⟩
  have hOldPair : (↑(Finset.univ : Finset (Fin X.count)) : Set (Fin X.count)).PairwiseDisjoint
      (fun j => (arrayFootprint movie (X.array j) scale).finsetCells) :=
    fun _ _ _ _ hn => (X.separated _ _ hn).disjoint_finsetCells (Int.natCast_nonneg oldGap)
  have hOldCharge :
      (∑ p : Fin X.count, footprintCharge M movie (X.array p)) = finiteRegionCharge (periodPalette M) input := by
    have hRead := X.periodCharge
    unfold finiteRegionCharge at hRead ⊢
    rw [Finset.sum_biUnion hOldPair] at hRead
    rw [← hRead]
    apply Finset.sum_congr rfl
    intro p _
    exact (arrayFootprint_charge M movie (X.array p) scale hScale).symm
  let Y : PhysicalCohortArrayPattern P M movie input room scale gap front bound :=
    ⟨X.count, X.count_le, placed, fun p => (hAtoms p).2.1.trans (X.height p), hFit, hPair, hTile,
      hCharge.trans hOldCharge⟩
  exact ⟨Y, rfl, hAtoms, hOrder⟩



end ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

end

/-! Wide shoulders for the exact finite cohort array without altering its surrounding marked cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings







end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

open scoped BigOperators



/-- Preserve all old native and network cuts and the finite literal birth
array. In the compressed chart every shoulder has one auxiliary period, while the
same interval in the real room has the prescribed larger period width. -/
theorem exists_shoulderTemplate_p2mProof_65bff5ba10ee
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {input : Finset (Site 3)} {old : HalfOpenLatticeBox 3} {scale oldGap front bound : ℕ}
    (X : PhysicalCohortArrayPattern P M movie input old scale oldGap front bound)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (hScale : Nat.ModEq (M : ℕ) scale 1)
    (hScalePos : 0 < scale)
    (room : HalfOpenLatticeBox 3) (levels : Fin 3 → Finset ℤ) (N floor gap W : ℕ) (period : ℕ+)
    (hLevels : ∀ j, (levels j).card ≤ N) (hGap : 2 * (period : ℕ) < gap)
    (hW : (period : ℕ) ≤ W) (hPeriod : (period : ℕ) ∣ W) :
    let keep := max floor (footprintPackingWidth (M : ℕ) scale gap bound)
    let growth := 2 * bound * (W - (period : ℕ))
    (∀ j, (capRoomTemplateWidth (period : ℕ) keep N growth : ℤ) ≤ room.upper j - room.lower j) →
    ∃ lo hi : Site 3,
    ∃ C : ∀ j, FiniteCutCompression (insert (lo j) (insert (hi j) (levels j))) period keep,
    ∃ g : Fin 3 → ℤ → ℤ,
    let compact := compressCutBox C ⟨lo, hi⟩
    ∃ Y : PhysicalCohortArrayPattern P M movie input compact scale gap front bound,
      Y.count = X.count ∧
      (∀ j, StrictMono (g j)) ∧ (∀ j u, g j u ≡ u [ZMOD (period : ℤ)]) ∧
      (∀ j u, u ∈ levels j → g j ((C j).compressed u) = u) ∧
      (∀ j, g j (compact.lower j) = lo j ∧ g j (compact.upper j) = hi j) ∧
      (∀ j, room.lower j ≤ lo j ∧ lo j < hi j ∧ hi j ≤ room.upper j) ∧
      ∀ p j, let F := arrayFootprint movie (Y.array p) scale
        g j (F.upper j) - g j (F.lower j) = F.upper j - F.lower j ∧
        g j (F.lower j - (period : ℤ)) = g j (F.lower j) - (W : ℤ) ∧
        g j (F.upper j + (period : ℤ)) = g j (F.upper j) + (W : ℤ) := by
  classical
  intro keep growth hRoom
  have hKeep : 0 < keep := by
    apply lt_of_lt_of_le _ (le_max_right floor _)
    unfold footprintPackingWidth
    exact M.pos.trans_le ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  obtain ⟨lo, hi, C, hNest, hSmall, hAvoid, hEdge, hExtra⟩ :=
    exists_capRoomTemplate period keep N growth hKeep levels hLevels room hRoom
  let compact := compressCutBox C (⟨lo, hi⟩ : HalfOpenLatticeBox 3)
  have hCompact (j : Fin 3) : compact.lower j < compact.upper j := by
    have h := hSmall j
    have hp := Int.natCast_pos.mpr hKeep
    change (keep : ℤ) ≤ compact.upper j - compact.lower j at h
    omega
  have hPacking (j : Fin 3) : (footprintPackingWidth (M : ℕ) scale gap X.count : ℤ) ≤
      compact.upper j - compact.lower j :=
    (Int.ofNat_le.mpr ((footprintPackingWidth_mono (M : ℕ) scale gap X.count_le).trans
      (le_max_right floor _))).trans (hSmall j)
  obtain ⟨Y, hY, _, hOrder⟩ := X.exists_diagonal_relocation hM hScale compact gap hPacking
  let F (p : Fin Y.count) := arrayFootprint movie (Y.array p) scale
  let f (j : Fin 3) := (C j).stretch
  have hGap' : 2 * (period : ℤ) < (gap : ℤ) := by exact_mod_cast hGap
  have hIn (p : Fin Y.count) (j : Fin 3) :
      compact.lower j < (F p).lower j - (period : ℤ) ∧ (F p).upper j + (period : ℤ) < compact.upper j := by
    have h := Y.clearance p j
    change compact.lower j + (gap : ℤ) ≤ (F p).lower j ∧
      (F p).upper j + (gap : ℤ) ≤ compact.upper j at h
    have hm := Int.natCast_nonneg (period : ℕ)
    exact ⟨by omega, by omega⟩
  have hPos (p : Fin Y.count) (j : Fin 3) : (F p).lower j < (F p).upper j := by
    exact sub_pos.mp (by
      change 0 < (arrayFootprint movie (Y.array p) scale).upper j -
        (arrayFootprint movie (Y.array p) scale).lower j
      rw [arrayFootprint_width]
      exact Int.natCast_pos.mpr (Nat.mul_pos hScalePos (deleteAxisBox movie (Y.array p).tile.val j).pos))
  have hPar (p q : Fin Y.count) (hpq : p.val < q.val) (j : Fin 3) :
      (F p).upper j + (period : ℤ) ≤ (F q).lower j - (period : ℤ) := by
    have h := hOrder p q hpq j
    change (F p).upper j + (gap : ℤ) ≤ (F q).lower j at h
    omega
  have hGrowth (j : Fin 3) :
      (2 * (Y.count : ℤ)) * ((W : ℤ) - (period : ℤ)) ≤
        f j (compact.upper j) - f j (compact.lower j) - (compact.upper j - compact.lower j) := by
    rw [show f j (compact.upper j) = hi j from (hEdge j).2,
      show f j (compact.lower j) = lo j from (hEdge j).1]
    apply le_trans _ (hExtra j)
    dsimp only [growth]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hW]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr Y.count_le) (by decide))
      (sub_nonneg.mpr (Int.ofNat_le.mpr hW))
  have hDiv : (period : ℤ) ∣ (W : ℤ) - (period : ℤ) := dvd_sub (Int.natCast_dvd_natCast.mpr hPeriod) (dvd_refl _)
  obtain ⟨g, hg, hGPhase, hGEdge, hGrow⟩ :=
    exists_extendingDiagonalCapShoulder period Y.count F compact.lower compact.upper hCompact f
      (fun j => (C j).mono) (fun j => (C j).phase) (period : ℤ) (W : ℤ) (Int.natCast_pos.mpr period.pos)
      (Int.ofNat_le.mpr hW) hDiv hIn hPos hPar hGrowth
  refine ⟨lo, hi, C, g, Y, hY, hg, hGPhase, ?_, ?_, ?_, hGrow⟩
  · intro j u hu
    rw [hGEdge j _ (hAvoid j u hu)]
    exact (C j).recovers _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))
  · intro j
    exact ⟨(hGEdge j _ (Or.inl le_rfl)).trans (hEdge j).1,
      (hGEdge j _ (Or.inr le_rfl)).trans (hEdge j).2⟩
  · intro j
    refine ⟨(hNest j).1, ?_, (hNest j).2.2⟩
    calc
      lo j = f j (compact.lower j) := (hEdge j).1.symm
      _ < f j (compact.upper j) := (C j).mono (hCompact j)
      _ = hi j := (hEdge j).2

end ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern.exists_shoulderTemplate_p2mProof_65bff5ba10ee := @ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern.exists_shoulderTemplate_p2mProof_65bff5ba10ee
