-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_singleMovePhase_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:10:42.200188+00:00
-- url     : https://prove2.me/submissions/36c91ee8-d946-4723-8070-b74833d015c2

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
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_79.hex_99.Def_RectangleTilingsReindexFiniteCharge
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_4a.hex_53.Def_RectangleTilingsSingleMoveChargeReadback
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_e1.hex_08.Def_RectangleTilingsGroupedTargetBlockFamily
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Theorems.hex_bc.hex_22.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_singleMoveExterior_three
import Theorems.hex_3b.hex_b3.Thm_ContinuousRectangleTilings_TwoAxisCondition_tile_actualPhase_of_projectedSlices_four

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





end ContinuousRectangleTilings

end

/-! Reorder coordinates of a literal finite tiling and its geometry. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}









theorem reindexRegion_sdiff (e : Fin m ≃ Fin n) (U V : Finset (Site n)) :
    reindexRegion e (U \ V) = reindexRegion e U \ reindexRegion e V := by
  ext u
  simp only [mem_reindexRegion, Finset.mem_sdiff]

theorem TwoAxisCondition.reindexPalette {P : Finset (Box n)} (hP : TwoAxisCondition P) (e : Fin m ≃ Fin n) :
    TwoAxisCondition (ContinuousRectangleTilings.reindexPalette e P) := by
  intro i j hij p q hp hq
  obtain ⟨R, hR, hi, hj⟩ := hP (e i) (e j) (fun h => hij (e.injective h)) p q hp hq
  exact ⟨reindexBox e R, Finset.mem_map.mpr ⟨R, hR, rfl⟩, hi, hj⟩



theorem AnchoredBox.reindex_finsetCells {P : Finset (Box n)} (A : AnchoredBox P) (e : Fin m ≃ Fin n) :
    (A.reindex e).finsetCells = reindexRegion e A.finsetCells := by
  ext u
  rw [mem_reindexRegion, AnchoredBox.mem_finsetCells_iff, AnchoredBox.mem_finsetCells_iff,
    AnchoredBox.mem_cells_iff_bounds, AnchoredBox.mem_cells_iff_bounds]
  constructor
  · intro h i
    simpa [AnchoredBox.reindex, reindexBox] using h (e.symm i)
  · intro h i
    simpa [AnchoredBox.reindex, reindexBox] using h (e i)

/-- The ambient permutation is applied to the entire palette together
with the sites, so the new partition still uses only its specified tiles. -/
theorem FiniteRegionTiling.reindex {P : Finset (Box n)} {U : Finset (Site n)}
    (h : FiniteRegionTiling P U) (e : Fin m ≃ Fin n) :
    FiniteRegionTiling (reindexPalette e P) (reindexRegion e U) := by
  classical
  obtain ⟨T, hSep, rfl⟩ := h
  let S := T.image (fun A => A.reindex e)
  refine ⟨S, ?_, ?_⟩
  · intro A hA B hB hNe
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
    change Disjoint (A'.reindex e).finsetCells (B'.reindex e).finsetCells
    rw [A'.reindex_finsetCells, B'.reindex_finsetCells]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hSep hA' hB' (fun h => hNe (by rw [h])))
      ((mem_reindexRegion _ _ _).mp hu) ((mem_reindexRegion _ _ _).mp hv)
  · ext u
    rw [mem_reindexRegion]
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨A, hA, hU⟩
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨B, hB, (mem_reindexRegion _ _ _).mp (B.reindex_finsetCells e ▸ hU)⟩
    · rintro ⟨B, hB, hU⟩
      exact ⟨B.reindex e, Finset.mem_image_of_mem _ hB,
        (B.reindex_finsetCells e).symm ▸ (mem_reindexRegion _ _ _).mpr hU⟩







end ContinuousRectangleTilings

end

/-! Exact region charge is equivariant under ambient axis permutations. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}













theorem reindexChargeMap_finiteRegion (e : Fin m ≃ Fin n) (P : Finset (Box n)) (U : Finset (Site n)) :
    reindexChargeMap e P (finiteRegionCharge P U) =
      finiteRegionCharge (reindexPalette e P) (reindexRegion e U) := by
  unfold finiteRegionCharge reindexRegion
  simp only [map_sum, Finset.sum_map, reindexChargeMap_monomial, Equiv.toEmbedding_apply]
  rfl



end ContinuousRectangleTilings

end

/-! Move any base axis to the distinguished normal of the cap charts. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}

theorem reindexRegion_union (e : Fin m ≃ Fin n) (U V : Finset (Site n)) :
    reindexRegion e (U ∪ V) = reindexRegion e U ∪ reindexRegion e V := by
  ext u
  simp only [mem_reindexRegion, Finset.mem_union]













end ContinuousRectangleTilings

end

/-! Assign exact absolute normal phases to the collector's scheduled slots. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}





theorem phaseResidue_readback (X : PeriodicMovieClip M movie) :
    ((X.phaseResidue.val : ℕ) : ℤ) = X.normalStart % (M : ℤ) := by
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')

theorem phaseGroup_eq_iff (X : PeriodicMovieClip M movie) (r : CollectorPhaseGroup M) :
    X.phaseGroup = r ↔ X.axis = movie.succAbove r.1 ∧ X.normalStart ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] := by
  have hrLo : (0 : ℤ) ≤ r.2.val := Int.natCast_nonneg _
  have hrHi : (r.2.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr r.2.isLt
  have hMod : (r.2.val : ℤ) % (M : ℤ) = (r.2.val : ℤ) := Int.emod_eq_of_lt hrLo hrHi
  constructor
  · intro h
    have ha : X.normal = r.1 := congrArg Prod.fst h
    have hp : X.phaseResidue = r.2 := congrArg Prod.snd h
    refine ⟨congrArg movie.succAbove ha, ?_⟩
    change X.normalStart % (M : ℤ) = (r.2.val : ℤ) % (M : ℤ)
    rw [hMod, ← X.phaseResidue_readback, hp]
  · rintro ⟨ha, hp⟩
    apply Prod.ext
    · exact Fin.succAbove_right_injective ha
    · apply Fin.ext
      apply Int.ofNat_inj.mp
      change ((X.phaseResidue.val : ℕ) : ℤ) = (r.2.val : ℤ)
      rw [X.phaseResidue_readback]
      rw [← hMod]
      exact hp



end ContinuousRectangleTilings.PeriodicMovieClip

end

/-! Select the literal normal window for a collector slot. A terminal that
retains its original endpoint margins lies in the central slab, including
when it meets an outer wall in its own normal direction. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



namespace SelectedLiteralPhaseWindow

variable {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}



theorem ordered (W : SelectedLiteralPhaseWindow A r pad) : W.start ≤ W.finish := by
  unfold finish
  omega



theorem terminalFilter_eq (W : SelectedLiteralPhaseWindow A r pad) {ι : Type} {movie : Fin 4}
    (S : Finset ι) (X : ι → PeriodicMovieClip M movie) :
    S.filter (fun p => (X p).axis = movie.succAbove r.1 ∧ (X p).normalStart ≡ W.start [ZMOD (M : ℤ)]) =
      S.filter (fun p => (X p).phaseGroup = r) := by
  ext p
  simp only [Finset.mem_filter, PeriodicMovieClip.phaseGroup_eq_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => h.trans W.startPhase, fun h => h.trans W.startPhase.symm⟩

theorem terminal_fits (W : SelectedLiteralPhaseWindow A r pad) {ι : Type} {movie : Fin 4}
    (time : ℤ) (height : ℕ) (S : Finset ι) (X : ι → PeriodicMovieClip M movie)
    (middle padded : Finset (Site 3))
    (hRoom : ∀ p ∈ S, (X p).footprint.IsNestedIn A ∧ time ≤ (X p).start ∧
      (X p).start + ((X p).width : ℤ) ≤ time + (height : ℤ))
    (hWalls : ∀ p ∈ S, (X p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ)))
    (hMiddle : ∀ p ∈ S, (X p).phaseGroup = r → Disjoint (X p).footprint.finsetCells middle)
    (hPadded : ∀ p ∈ S, (X p).phaseGroup = r → Disjoint (X p).footprint.finsetCells padded) :
    (S.filter (fun p => (X p).axis = movie.succAbove r.1 ∧ (X p).normalStart ≡ W.start [ZMOD (M : ℤ)])).biUnion
      (fun p => extrudedRegion movie (X p).start (X p).width (X p).footprint.finsetCells) ⊆
        extrudedRegion movie time height (A.finsetCells \ ((phaseCapCells A r.1 W.start W.finish ∪ middle) ∪ padded)) := by
  rw [W.terminalFilter_eq S X]
  intro u hu
  obtain ⟨p, hp, hClip⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hp, hGroup⟩ := Finset.mem_filter.mp hp
  obtain ⟨hNest, hStart, hEnd⟩ := hRoom p hp
  obtain ⟨hTimeLo, hTimeHi, hFoot⟩ := (mem_extrudedRegion _ _ _ _ u).mp hClip
  obtain ⟨hCutLo, hCutHi⟩ := W.retains time height (X p) hGroup (hWalls p hp)
  have hNormal : (X p).normal = r.1 := congrArg Prod.fst hGroup
  have hCut : (X p).normalStart + ((X p).normalLength : ℤ) = (X p).footprint.upper r.1 := by
    rw [(X p).normalLength_cast, add_sub_cancel, hNormal]
  rw [hCut] at hCutHi
  have hCenter : movie.removeNth u ∈ (A.axisSlab r.1 W.start W.finish).finsetCells := by
    apply ((A.axisSlab r.1 W.start W.finish).mem_finsetCells_iff _).mpr
    intro j
    have hA := (A.mem_finsetCells_iff _).mp (hNest.finsetCells_subset hFoot) j
    by_cases hj : j = r.1
    · subst j
      have hF := ((X p).footprint.mem_finsetCells_iff _).mp hFoot r.1
      have hLow : W.start ≤ (X p).footprint.lower r.1 := by
        simpa only [PeriodicMovieClip.normalStart, hNormal] using hCutLo
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        (And.intro (hLow.trans hF.1) (hF.2.trans_le hCutHi))
    · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hA
  refine (mem_extrudedRegion _ _ _ _ u).mpr
    ⟨hStart.trans hTimeLo, hTimeHi.trans_le hEnd, Finset.mem_sdiff.mpr ⟨hNest.finsetCells_subset hFoot, ?_⟩⟩
  intro h
  rcases Finset.mem_union.mp h with hc | hpad
  · rcases Finset.mem_union.mp hc with hc | hmid
    · exact (Finset.disjoint_left.mp
        (phaseCaps_partition A r.1 W.start W.finish W.startInside W.ordered W.finishInside).1) hc hCenter
    · exact (Finset.disjoint_left.mp (hMiddle p hp hGroup)) hFoot hmid
  · exact (Finset.disjoint_left.mp (hPadded p hp hGroup)) hFoot hpad

end SelectedLiteralPhaseWindow
end ContinuousRectangleTilings

end

/-! A one-channel stage has two real complementary terminals. The
common literal normal span means both are present in each selected
block, or both are absent. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

theorem pair_biUnion {α : Type} [DecidableEq α] (A B : Finset α) :
    (Finset.univ : Finset Bool).biUnion (fun p => if p then B else A) = A ∪ B := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨b, h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩

theorem pair_actualPhase_readback
    {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}
    (W : SelectedLiteralPhaseWindow A r pad) (L R : PeriodicMovieClip M movie)
    (hL : L.phaseGroup = r) (hR : R.phaseGroup = r)
    (hs : R.normalStart = L.normalStart) (hn : R.normalLength = L.normalLength)
    (hDis : Disjoint L.movieCells R.movieCells) :
    let clip (b : Bool) := if b then R else L
    let phase := (Finset.univ : Finset Bool).filter fun p =>
      (clip p).axis = movie.succAbove r.1 ∧ (clip p).normalStart ≡ W.start [ZMOD (M : ℤ)]
    phase = Finset.univ ∧
    (phase.biUnion fun p => (clip p).movieCells) = L.movieCells ∪ R.movieCells ∧
    (phase : Set Bool).PairwiseDisjoint (fun p => (clip p).movieCells) ∧
    ∀ z : ℤ, ((phase.filter fun p => (clip p).normalStart ≤ z ∧
      z < (clip p).normalStart + ((clip p).normalLength : ℤ)).biUnion fun p => (clip p).crossSection) =
      if L.normalStart ≤ z ∧ z < L.normalStart + (L.normalLength : ℤ)
      then L.crossSection ∪ R.crossSection else ∅ := by
  intro clip phase
  have hPhase : phase = Finset.univ := by
    change ((Finset.univ : Finset Bool).filter _) = _
    rw [W.terminalFilter_eq Finset.univ clip]
    apply Finset.filter_true_of_mem
    intro b _
    cases b
    · exact hL
    · exact hR
  refine ⟨hPhase, ?_, ?_, ?_⟩
  · rw [hPhase]
    have h := pair_biUnion L.movieCells R.movieCells
    have he (b : Bool) : (clip b).movieCells = if b then R.movieCells else L.movieCells := by cases b <;> rfl
    simpa only [he] using h
  · intro b _ c _ hne
    cases b <;> cases c
    · exact (hne rfl).elim
    · exact hDis
    · exact hDis.symm
    · exact (hne rfl).elim
  · intro z
    let active := L.normalStart ≤ z ∧ z < L.normalStart + (L.normalLength : ℤ)
    have hTest (b : Bool) : ((clip b).normalStart ≤ z ∧
        z < (clip b).normalStart + ((clip b).normalLength : ℤ)) ↔ active := by
      cases b
      · rfl
      · change (R.normalStart ≤ z ∧ z < R.normalStart + (R.normalLength : ℤ)) ↔ _
        rw [hs, hn]
    have he (b : Bool) : (clip b).crossSection = if b then R.crossSection else L.crossSection := by cases b <;> rfl
    by_cases ha : active
    · have hAll : (phase.filter fun p => (clip p).normalStart ≤ z ∧
          z < (clip p).normalStart + ((clip p).normalLength : ℤ)) = Finset.univ := by
        rw [hPhase]
        exact Finset.filter_true_of_mem (fun b _ => (hTest b).mpr ha)
      rw [hAll, if_pos ha]
      simpa only [he] using pair_biUnion L.crossSection R.crossSection
    · have hNone : (phase.filter fun p => (clip p).normalStart ≤ z ∧
          z < (clip p).normalStart + ((clip p).normalLength : ℤ)) = ∅ := by
        apply Finset.filter_false_of_mem
        intro b _ h
        exact ha ((hTest b).mp h)
      rw [hNone, if_neg ha]
      simp

end PeriodicMovieClip
end ContinuousRectangleTilings

end

/-! Lift the fixed-mesh one-channel movement through the actual
normal blocks of a phase. The moving ports retain their full original
support, and the positive shell restores the literal continuing lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem TwoAxisCondition.exists_singleMovePhase_four_p2mProof_0c8d3e567ac0 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) (rAxis : Fin 3) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
    ∀ bound : ℕ, ∃ gap depth mesh : ℕ, 0 < mesh ∧
    ∀ {r : CollectorPhaseGroup M} {pad : ℕ}
      (hr : r.1 = rAxis) (A : HalfOpenLatticeBox 3) (window : SelectedLiteralPhaseWindow A r pad)
      (time : ℤ) (height : ℕ) (source : PeriodicMovieClip M movie)
      (shift : Site 3) (before after : ℕ)
      {ι ρ : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
      (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3) (physical raw : Finset (Site 3)),
    let target := movie.succAbove r.1
    let base := projectedLatticeBox (extrudedBox movie time height A) target
    let e := phaseMovieFirstEquiv movie r.1
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let clip (p : Bool) := if p then R else L
    let middle := I.biUnion fun p => (W p).finsetCells
    let padded := J.biUnion fun p => (E p).finsetCells
    let wrapper := phaseCapCells A r.1 window.start window.finish ∪ middle
    let z (k : ℕ) := window.start + ((k * (M : ℕ) : ℕ) : ℤ)
    let lateral (B : HalfOpenLatticeBox 3) := (projectedLatticeBox (extrudedBox movie time height B) target).finsetCells
    let activeW (k : ℕ) := I.filter fun p => (W p).lower r.1 ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper r.1
    let activeE (k : ℕ) := J.filter fun p => (E p).lower r.1 ≤ z k ∧ z k + (M : ℤ) ≤ (E p).upper r.1
    let stationary (k : ℕ) := ((activeW k).biUnion fun p => lateral (W p)) ∪ (activeE k).biUnion (fun p => lateral (E p))
    let active (k : ℕ) := source.normalStart ≤ z k ∧ z k < source.normalStart + (source.normalLength : ℤ)
    let input := (projectedLatticeBox L.box target).reindex e
    let output := (projectedLatticeBox R.box target).reindex e
    (M : ℕ) ∣ height → (∀ j, A.lower j ≤ A.upper j) →
    source.phaseGroup = r → (∀ j, (M : ℤ) ∣ shift j) → shift source.normal = 0 →
    (M : ℕ) ∣ before + after → before + after ≤ height →
    (∀ p : Bool, (clip p).footprint.IsNestedIn A) →
    (∀ p : Bool, (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))) →
    (∀ p : Bool, Disjoint (clip p).footprint.finsetCells middle ∧ Disjoint (clip p).footprint.finsetCells padded) →
    (∀ p ∈ I, (W p).IsNestedIn (A.axisSlab r.1 window.start window.finish) ∧
      (W p).lower r.1 ≡ window.start [ZMOD (M : ℤ)] ∧ (W p).upper r.1 ≡ window.start [ZMOD (M : ℤ)]) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
    physical ⊆ wrapper → physical ⊆ A.finsetCells →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    Disjoint physical padded →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      max window.start ((E p).lower r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      min window.finish ((E p).upper r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ r.1, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    ((J : Set ρ).PairwiseDisjoint fun p => (E p).finsetCells) → Disjoint middle padded →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ padded) →
    raw ⊆ padded → FiniteRegionTiling P (extrudedRegion movie time height (padded \ raw)) →
    (∀ k < window.n, Nonempty (SingleMoveBlockGeometry minimum bound gap depth mesh time height
      (reindexRegion e (base.finsetCells \ stationary k)) input output (active k))) →
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \ (L.movieCells ∪ R.movieCells)) := by
  classical
  let Q := phaseTargetBlockPalette P movie rAxis
  have hQ : TwoAxisCondition Q :=
    (hP.deleteAxisPalette (movie.succAbove rAxis)).reindexPalette (phaseMovieFirstEquiv movie rAxis)
  obtain ⟨D, hD, select⟩ := hQ.exists_singleMoveExterior_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  have hQM (B : Box 3) (hB : B ∈ Q) (j : Fin 3) : (B j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hB
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hC
    exact hM T hT ((movie.succAbove rAxis).succAbove (phaseMovieFirstEquiv movie rAxis j))
  obtain ⟨minimum, _, hm, _, _, select⟩ := select M hQM hDM
  refine ⟨minimum, hm, fun bound => ?_⟩
  obtain ⟨gap, depth, mesh, hmesh, fill⟩ := select bound
  refine ⟨gap, depth, mesh, hmesh, ?_⟩
  intro r pad hr A window time height source shift before after ι ρ I W J E physical raw
    target base e L R clip middle padded wrapper z lateral activeW activeE stationary active input output
    hHeight hOrder hSource hShift hKeep hPeriod hEnds hNest hWall hAvoid hW hWQ hPhy hPhyA hCharge
    hPhySep hE hPairs hMid hWrap hRaw hShell hGeometry
  have hPair := source.recodingSingleClip_slicePair hP hM shift time height before after
    hHeight hShift hKeep hPeriod hEnds
  obtain ⟨hDis, hZero, hL, hR, hSL, hSR, hNL, hNR, hCross⟩ := hPair
  have hLr : L.phaseGroup = r := hL.trans hSource
  have hRr : R.phaseGroup = r := hR.trans hSource
  obtain ⟨hAll, hTermRead, _, hPortRead⟩ := PeriodicMovieClip.pair_actualPhase_readback window L R hLr hRr
    (hSR.trans hSL.symm) (hNR.trans hNL.symm) hDis
  let S : Finset Bool := Finset.univ
  let phase := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ window.start [ZMOD (M : ℤ)]
  have hAll' : phase = S := hAll
  have hTerm : (phase.biUnion fun p => (clip p).movieCells) = L.movieCells ∪ R.movieCells := hTermRead
  have hAllDis : (S : Set Bool).PairwiseDisjoint fun p =>
      extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells := by
    intro b _ c _ hne
    cases b <;> cases c
    · exact (hne rfl).elim
    · exact hDis
    · exact hDis.symm
    · exact (hne rfl).elim
  have hPortZero : finiteRegionCharge P (S.biUnion fun p =>
      extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) = 0 := by
    change finiteRegionCharge P (S.biUnion fun p => (clip p).movieCells) = 0
    rw [← hAll', hTerm]
    exact hZero
  have hRoom (p : Bool) (_ : p ∈ S) : (clip p).footprint.IsNestedIn A ∧ time ≤ (clip p).start ∧
      (clip p).start + ((clip p).width : ℤ) ≤ time + (height : ℤ) := by
    have hn : ((before + after : ℕ) : ℤ) ≤ (height : ℤ) := Int.ofNat_le.mpr hEnds
    push_cast at hn
    cases p
    · exact ⟨hNest false, le_rfl, by change time + (before : ℤ) ≤ time + (height : ℤ); omega⟩
    · exact ⟨hNest true, by change time ≤ time + (height : ℤ) - (after : ℤ); omega,
        by change time + (height : ℤ) - (after : ℤ) + (after : ℤ) ≤ time + (height : ℤ); omega⟩
  have hFit := window.terminal_fits time height S clip middle padded hRoom (fun p _ => hWall p)
    (fun p _ _ => (hAvoid p).1) (fun p _ _ => (hAvoid p).2)
  have hAxis (p : Bool) : (clip p).axis = target := by
    have h : (clip p).phaseGroup = r := by cases p; exact hLr; exact hRr
    exact ((clip p).phaseGroup_eq_iff r).mp h |>.1
  have hIn : input.finsetCells = reindexRegion e L.crossSection := by
    dsimp only [input]
    rw [HalfOpenLatticeBox.reindex_finsetCells]
    have h := (hAxis false).symm
    change target = L.axis at h
    rw [h]
    rfl
  have hOut : output.finsetCells = reindexRegion e R.crossSection := by
    dsimp only [output]
    rw [HalfOpenLatticeBox.reindex_finsetCells]
    have h := (hAxis true).symm
    change target = R.axis at h
    rw [h]
    rfl
  have hTarget : target = source.axis := by
    have h := (source.phaseGroup_eq_iff r).mp hSource
    exact h.1.symm
  have hQeq : Q = ContinuousRectangleTilings.reindexPalette e (ContinuousRectangleTilings.deleteAxisPalette P target) := by
    dsimp only [Q, e, target, phaseTargetBlockPalette]
    rw [hr]
  have main := hP.tile_actualPhase_of_projectedSlices_four M hM movie r.1 A time height hHeight
    window.start window.n window.startInside window.finishInside hOrder I W J E physical raw S clip
    hW hWQ hPhy hPhyA hCharge hPhySep hE hPairs hMid hAllDis hPortZero hFit hWrap hRaw hShell
  refine ?_
  have hFull := main (fun k hk _ => by
    obtain ⟨G⟩ := hGeometry k hk
    have hPairQ (ha : active k) :
        finiteRegionCharge Q input.finsetCells + finiteRegionCharge Q output.finsetCells = 0 := by
      have hLen : 0 < source.normalLength := by
        rcases ha with ⟨hl, hu⟩
        by_contra! he
        have hz : source.normalLength = 0 := by omega
        rw [hz, Nat.cast_zero, add_zero] at hu
        omega
      have hS := (hCross hLen).2
      rw [hIn, hOut, hQeq, hTarget, ← reindexChargeMap_finiteRegion, ← reindexChargeMap_finiteRegion,
        ← map_add, hS, map_zero]
    have hTile := fill G.chart 0 time height input output G.start G.finish (active k)
      hHeight G.full hPairQ G.terminalSep G.terminal
    let U := base.finsetCells \ stationary k
    let V := (phase.filter fun p => (clip p).normalStart ≤ z k ∧
      z k < (clip p).normalStart + ((clip p).normalLength : ℤ)).biUnion fun p => (clip p).crossSection
    have hPorts : reindexRegion e V = if active k then input.finsetCells ∪ output.finsetCells else ∅ := by
      have hRead := hPortRead (z k)
      change V = _ at hRead
      rw [hRead]
      by_cases hAct : active k
      · have ha : L.normalStart ≤ z k ∧ z k < L.normalStart + (L.normalLength : ℤ) := by
          simpa only [hSL, hNL] using hAct
        rw [if_pos ha, if_pos hAct, reindexRegion_union, hIn, hOut]
      · have ha : ¬ (L.normalStart ≤ z k ∧ z k < L.normalStart + (L.normalLength : ℤ)) := by
          simpa only [hSL, hNL] using hAct
        rw [if_neg ha, if_neg hAct]
        simp [reindexRegion]
    change FiniteRegionTiling Q (reindexRegion e U \ _) at hTile
    have hTile' : FiniteRegionTiling Q (reindexRegion e U \ reindexRegion e V) := by
      by_cases ha : active k
      · rw [hPorts, if_pos ha]
        simpa only [if_pos ha] using hTile
      · rw [hPorts, if_neg ha]
        simpa only [if_neg ha] using hTile
    rw [← reindexRegion_sdiff, hQeq] at hTile'
    have back := hTile'.reindex e.symm
    have hBack : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P target) (U \ V) := by simpa only [reindexPalette_symm_reindex, reindexRegion_symm_reindex] using back
    have hForm : U \ V = base.finsetCells \ (stationary k ∪ V) := by
      ext u
      simp only [U, Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [hForm] at hBack
    exact hBack)
  change FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \
    (phase.biUnion fun p => (clip p).movieCells)) at hFull
  rwa [hTerm] at hFull

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_singleMovePhase_four_p2mProof_0c8d3e567ac0 := @ContinuousRectangleTilings.TwoAxisCondition.exists_singleMovePhase_four_p2mProof_0c8d3e567ac0
