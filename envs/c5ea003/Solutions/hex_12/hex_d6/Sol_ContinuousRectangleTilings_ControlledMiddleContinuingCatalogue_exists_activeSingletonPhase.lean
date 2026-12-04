-- Prove2me | solution 1 for ContinuousRectangleTilings.ControlledMiddleContinuingCatalogue.exists_activeSingletonPhase
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:47:25.643845+00:00
-- url     : https://prove2.me/submissions/f894adb6-351a-4456-b0ab-baa72792654b

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_62.hex_23.Def_RectangleTilingsActualSpineRestoreGroupedPhysical
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_15.hex_2e.Def_RectangleTilingsActualSpineSingletonPlan
import Definitions.hex_e8.hex_8c.Def_RectangleTilingsCollectorPhaseForeignRegistry
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_62.hex_e0.Def_RectangleTilingsTwoEndedSingletonParkedCollector
import Definitions.hex_24.hex_61.Def_RectangleTilingsPositiveSpineCollectorPhase
import Definitions.hex_79.hex_99.Def_RectangleTilingsReindexFiniteCharge
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_4c.hex_78.Def_RectangleTilingsUniformFourPhaseSpine
import Definitions.hex_e0.hex_f6.Def_RectangleTilingsControlledMiddleContinuingCatalogue
import Definitions.hex_af.hex_ac.Def_RectangleTilingsUniformProjectedPhaseSpine
import Definitions.hex_5b.hex_b3.Def_RectangleTilingsSingletonParkedPhaseSolver
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_1a.hex_48.Def_RectangleTilingsProjectedPhasePaletteFamily
import Definitions.hex_e6.hex_9f.Def_RectangleTilingsProjectedPhaseInputs
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_04.hex_e2.Def_RectangleTilingsSingletonParkedCollectorBlocks
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_70.hex_f2.Def_RectangleTilingsMiddleContinuingCatalogue
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Theorems.hex_1e.hex_08.Thm_ContinuousRectangleTilings_projectedPhaseInputs_of_collectorForeign
import Theorems.hex_6a.hex_c3.Thm_ContinuousRectangleTilings_PositivePhaseSpine_nativeFirst_singletonPlan

/-! Reorder coordinates of a literal finite tiling and its geometry. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}









theorem reindexRegion_sdiff (e : Fin m ≃ Fin n) (U V : Finset (Site n)) :
    reindexRegion e (U \ V) = reindexRegion e U \ reindexRegion e V := by
  ext u
  simp only [mem_reindexRegion, Finset.mem_sdiff]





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

theorem finiteRegionCharge_reindex_zero_iff (e : Fin m ≃ Fin n) (P : Finset (Box n)) (U : Finset (Site n)) :
    finiteRegionCharge (reindexPalette e P) (reindexRegion e U) = 0 ↔ finiteRegionCharge P U = 0 := by
  constructor
  · intro h
    have hz := congrArg (reindexChargeMap e.symm (reindexPalette e P)) h
    have hh : finiteRegionCharge (reindexPalette e.symm (reindexPalette e P)) U = 0 := by
      simpa only [reindexChargeMap_finiteRegion, map_zero, reindexRegion_symm_reindex] using hz
    exact (congrArg (fun R : Finset (Box n) => finiteRegionCharge R U = 0)
      (reindexPalette_symm_reindex e P)) ▸ hh
  · intro h
    rw [← reindexChargeMap_finiteRegion, h, map_zero]

end ContinuousRectangleTilings

end

/-! Move any base axis to the distinguished normal of the cap charts. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}









theorem HalfOpenLatticeBox.SeparatedBy.reindex {A B : HalfOpenLatticeBox n} {g : ℤ}
    (h : A.SeparatedBy B g) (e : Fin m ≃ Fin n) :
    (A.reindex e).SeparatedBy (B.reindex e) g := by
  obtain ⟨j, hJ⟩ := h
  refine ⟨e.symm j, ?_⟩
  simpa [HalfOpenLatticeBox.reindex] using hJ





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







theorem terminalFilter_eq (W : SelectedLiteralPhaseWindow A r pad) {ι : Type} {movie : Fin 4}
    (S : Finset ι) (X : ι → PeriodicMovieClip M movie) :
    S.filter (fun p => (X p).axis = movie.succAbove r.1 ∧ (X p).normalStart ≡ W.start [ZMOD (M : ℤ)]) =
      S.filter (fun p => (X p).phaseGroup = r) := by
  ext p
  simp only [Finset.mem_filter, PeriodicMovieClip.phaseGroup_eq_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => h.trans W.startPhase, fun h => h.trans W.startPhase.symm⟩



end SelectedLiteralPhaseWindow
end ContinuousRectangleTilings

end

/-! The grouped held rooms are used for geometric selection. Their
already positive interiors restore the original literal physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem grouped_physical_complement_charge_zero {d : ℕ} {P : Finset (Box d)}
    {ambient physical grouped : Finset (Site d)}
    (hSub : physical ⊆ grouped) (hAmbient : grouped ⊆ ambient)
    (hZero : finiteRegionCharge P (ambient \ physical) = 0)
    (hPatch : FiniteRegionTiling P (grouped \ physical)) :
    finiteRegionCharge P (ambient \ grouped) = 0 := by
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hAmbient, sub_eq_zero]
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ (hSub.trans hAmbient), sub_eq_zero] at hZero
  have hp := hPatch.charge_eq_zero
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub, sub_eq_zero] at hp
  exact hZero.trans hp.symm



end ContinuousRectangleTilings

end

/-! Keep the actual phase cuts and their two literal cap depths in
the normal-first chart. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

theorem SelectedLiteralPhaseWindow.reindexedCapReadback {M : ℕ+} {A : HalfOpenLatticeBox 3}
    {r : CollectorPhaseGroup M} {pad : ℕ} (W : SelectedLiteralPhaseWindow A r pad)
    (e : Fin 3 ≃ Fin 3) (he : e 0 = r.1) :
    let B := A.reindex e
    B.lower 0 ≤ W.start ∧ W.finish ≤ B.upper 0 ∧ W.finish ≡ W.start [ZMOD (M : ℤ)] ∧
    W.start - B.lower 0 ≤ ((pad + (M : ℕ) : ℕ) : ℤ) ∧ B.upper 0 - W.finish ≤ ((pad + (M : ℕ) : ℕ) : ℤ) ∧
    ∀ b : Bool, phaseCapSideDepth B W.start W.finish b = 0 ∨ pad ≤ phaseCapSideDepth B W.start W.finish b := by
  intro B
  have hl : B.lower 0 = A.lower r.1 := congrArg A.lower he
  have hu : B.upper 0 = A.upper r.1 := congrArg A.upper he
  refine ⟨hl.symm ▸ W.startInside, hu.symm ▸ W.finishInside,
    W.finishPhase.trans W.startPhase.symm, ?_, ?_, ?_⟩
  · rw [hl]
    exact W.lowerDepth.le
  · rw [hu]
    exact W.upperDepth.le
  · intro b
    cases b
    · simp only [phaseCapSideDepth, Bool.false_eq_true, if_false, hl]
      have h := W.lowerAtWall
      split at h
      · exact Or.inl (by rw [h, sub_self]; rfl)
      · have hc := Int.toNat_of_nonneg (sub_nonneg.mpr W.startInside)
        exact Or.inr (Int.ofNat_le.mp (hc.symm ▸ h))
    · simp only [phaseCapSideDepth, if_true, hu]
      have h := W.upperAtWall
      change (if A.upper r.1 ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] then W.finish = A.upper r.1
        else (pad : ℤ) ≤ A.upper r.1 - W.finish) at h
      split at h
      · exact Or.inl (by rw [h, sub_self]; rfl)
      · have hc := Int.toNat_of_nonneg (sub_nonneg.mpr W.finishInside)
        exact Or.inr (Int.ofNat_le.mp (hc.symm ▸ h))

end ContinuousRectangleTilings

end

/-! A phase plan uses terminal geometry only after its literal axis/phase
filter. It can retain the full original terminal catalogue for the charge
ledger while checking clearances only for the current phase's terminals. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace ContinuousRectangleTilings

theorem SingletonParkedPhasePlan.extend_terminalSet
    {ν ε τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {axis : Fin 3}
    {A : HalfOpenLatticeBox 3} {time start : ℤ} {height n : ℕ}
    {I : Finset ν} {W : ν → HalfOpenLatticeBox 3} {J : Finset ε} {E : ε → HalfOpenLatticeBox 3}
    {physical raw : Finset (Site 3)} {T S : Finset τ} {clip : τ → PeriodicMovieClip M movie} {upper : τ → Bool}
    {minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ}
    (H : SingletonParkedPhasePlan P M movie axis A time height start n I W J E physical raw T clip upper
      minimum nativeCount carrierCount oldBound oldClear C mesh)
    (hGroup : T.filter (fun p => (clip p).axis = movie.succAbove axis ∧
        (clip p).normalStart ≡ start [ZMOD (M : ℤ)]) =
      S.filter (fun p => (clip p).axis = movie.succAbove axis ∧
        (clip p).normalStart ≡ start [ZMOD (M : ℤ)]))
    (hCount : J.card + S.card ≤ carrierCount) :
    SingletonParkedPhasePlan P M movie axis A time height start n I W J E physical raw S clip upper
      minimum nativeCount carrierCount oldBound oldClear C mesh := by
  refine {
    start_inside := H.start_inside
    finish_inside := H.finish_inside
    ordered := H.ordered
    native := H.native
    native_charge := H.native_charge
    physical_wrapper := H.physical_wrapper
    physical_inside := H.physical_inside
    ambient_charge := H.ambient_charge
    physical_foreign := H.physical_foreign
    foreign := H.foreign
    foreign_pair := H.foreign_pair
    middle_foreign := H.middle_foreign
    terminal_fits := ?_
    raw_subset := H.raw_subset
    shell := H.shell
    native_count := H.native_count
    carrier_count := hCount
    blocks := ?_ }
  · simpa only [hGroup] using H.terminal_fits
  · simpa only [hGroup] using H.blocks

namespace SingletonParkedCollectorPhase

variable {τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
  {physical raw : Finset (Site 3)} {T : Finset τ} {clip : τ → PeriodicMovieClip M movie} {upper : τ → Bool}
  {time : ℤ} {height : ℕ} {r : CollectorPhaseGroup M}
  {minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ}





end SingletonParkedCollectorPhase

theorem SelectedLiteralPhaseWindow.active_terminalFilter
    {τ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}
    (window : SelectedLiteralPhaseWindow A r pad) (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) :
    (S.filter (fun p => (clip p).phaseGroup = r)).filter (fun p => (clip p).axis = movie.succAbove r.1 ∧
      (clip p).normalStart ≡ window.start [ZMOD (M : ℤ)]) =
    S.filter (fun p => (clip p).axis = movie.succAbove r.1 ∧
      (clip p).normalStart ≡ window.start [ZMOD (M : ℤ)]) := by
  classical
  rw [window.terminalFilter_eq, window.terminalFilter_eq]
  simp only [Finset.filter_filter, and_self]

end ContinuousRectangleTilings

end

/-! Register the original reserved continuing boxes and all original terminal keys
in a collector phase in its normal-first projected chart. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem collectorPhaseForeign_reserved {ι τ : Type} (e : Fin 3 ≃ Fin 3)
    (I : Finset ι) (E : ι → HalfOpenLatticeBox 3) (ends : τ → HalfOpenLatticeBox 3) :
    (I.disjSum (∅ : Finset τ)).biUnion (fun q => (collectorPhaseForeign e E ends q).finsetCells) =
      reindexRegion e (I.biUnion (fun q => (E q).finsetCells)) := by
  rw [reindexRegion_biUnion]
  ext u
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨q | b, hq, hu⟩
    · exact ⟨q, Finset.inl_mem_disjSum.mp hq, by simpa [collectorPhaseForeign, HalfOpenLatticeBox.reindex_finsetCells] using hu⟩
    · exact (Finset.notMem_empty b (Finset.inr_mem_disjSum.mp hq)).elim
  · rintro ⟨q, hq, hu⟩
    exact ⟨.inl q, Finset.inl_mem_disjSum.mpr hq, by
      simpa [collectorPhaseForeign, HalfOpenLatticeBox.reindex_finsetCells] using hu⟩

theorem collectorPhaseRaw_reindex {κ : Type} [Fintype κ] (e : Fin 3 ≃ Fin 3)
    (raw : κ → HalfOpenLatticeBox 3) :
    (Finset.univ.biUnion (fun i => ((raw i).reindex e).finsetCells)) =
      reindexRegion e (Finset.univ.biUnion (fun i => (raw i).finsetCells)) := by
  rw [reindexRegion_biUnion]
  exact Finset.biUnion_congr rfl (fun i _ => HalfOpenLatticeBox.reindex_finsetCells (raw i) e)



end ContinuousRectangleTilings

end

/-! Store the actual original-key plan in the collector phase datatype.
Its positive native complement is exactly the one proved by the spine
adapter, with no relabeling of physical or terminal owners.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.SingletonParkedPhasePlan

variable {ν ε τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {A : HalfOpenLatticeBox 3} {time : ℤ} {height : ℕ} {r : CollectorPhaseGroup M}
  {pad : ℕ} {window : SelectedLiteralPhaseWindow A r pad}
  {I : Finset ν} {W : ν → HalfOpenLatticeBox 3} {J : Finset ε} {E : ε → HalfOpenLatticeBox 3}
  {physical raw : Finset (Site 3)} {S : Finset τ} {clip : τ → PeriodicMovieClip M movie} {upper : τ → Bool}
  {minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ}





theorem asCollectorPhase_positive
    (H : SingletonParkedPhasePlan P M movie r.1 A time height window.start window.n
      I W J E physical raw S clip upper minimum nativeCount carrierCount oldBound oldClear C mesh)
    (hPositive : FiniteRegionTiling (deleteAxisPalette P movie)
      (((phaseCapCells A r.1 window.start window.finish ∪ I.biUnion (fun p => (W p).finsetCells)) \ physical) \
        J.biUnion (fun p => (E p).finsetCells))) :
    FiniteRegionTiling (deleteAxisPalette P movie) H.asCollectorPhase.nativeComplement := hPositive

end ContinuousRectangleTilings.SingletonParkedPhasePlan

end

/-! Apply the constructed, counted positive spine to the literal
parked collector. The tagged registry includes both the unchanged
continuing boxes and original terminal footprints before W is selected.
-/

set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical



theorem ActualPositivePhaseSpine.nativeFirst_singletonPlan
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (A : HalfOpenLatticeBox 3) (r : CollectorPhaseGroup M) (pad : ℕ)
    (window : SelectedLiteralPhaseWindow A r pad) (time : ℤ)
    (height minimum nativeCount carrierCount oldBound oldClear C mesh fine : ℕ)
    (hC : 0 < C) (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (hLateral : ∀ j ≠ r.1, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j)
    (hA : ∀ j, A.lower j ≤ A.upper j)
    {ε τ : Type} (physical raw : Finset (Site 3)) (J : Finset ε) (E : ε → HalfOpenLatticeBox 3)
    (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool) (count earlyGap : ℕ)
    (spine : ActualPositivePhaseSpine
      (reindexPalette (actualSpineNativeEquiv movie r.1) (deleteAxisPalette P movie))
      (A.reindex (actualSpineNativeEquiv movie r.1)) window.start window.finish M fine
      (A.reindex (actualSpineNativeEquiv movie r.1)).lower
      (reindexRegion (actualSpineNativeEquiv movie r.1) physical)
      (reindexRegion (actualSpineNativeEquiv movie r.1) (J.biUnion fun p => (E p).finsetCells))
      (J.disjSum S)
      (Sum.elim (fun p => (E p).reindex (actualSpineNativeEquiv movie r.1))
        (fun p => (clip p).footprint.reindex (actualSpineNativeEquiv movie r.1))) count earlyGap) :
    count ≤ nativeCount → 3 * mesh + 3 * C + 1 + oldClear ≤ earlyGap →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      max window.start ((E p).lower r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      min window.finish ((E p).upper r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ r.1, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      (∀ j ≠ r.1, (C : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
      (∀ j ≠ r.1, ((E p).lower j = A.lower j ∨ 4 * (C : ℤ) ≤ (E p).lower j - A.lower j) ∧
        ((E p).upper j = A.upper j ∨ 4 * (C : ℤ) ≤ A.upper j - (E p).upper j)) ∧
      (∀ j ≠ r.1, A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) →
    ((J : Set ε).Pairwise fun p q => (E p).SeparatedBy (E q) (6 * (C : ℤ) + 1)) →
    (∀ p ∈ S, (clip p).footprint.IsNestedIn A ∧
      (time ≤ (clip p).start ∧ (clip p).start + ((clip p).width : ℤ) ≤ time + (height : ℤ)) ∧
      (if upper p then (clip p).start + ((clip p).width : ℤ) = time + (height : ℤ) else (clip p).start = time) ∧
      (minimum ≤ (clip p).width ∧ (clip p).width ≤ oldBound) ∧
      (∀ j ≠ (clip p).normal, (minimum : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j ∧
        (clip p).footprint.upper j - (clip p).footprint.lower j ≤ (oldBound : ℤ)) ∧
      (∀ j ≠ (clip p).normal, A.lower j + (oldClear : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j)) →
    (∀ p ∈ S, (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))) →
    ((S : Set τ).Pairwise fun p q => upper p = upper q →
      (clip p).footprint.SeparatedBy (clip q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ))) →
    (∀ p ∈ S, ∀ q ∈ J, (clip p).footprint.SeparatedBy (E q)
      (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    (∀ p ∈ J, Disjoint physical (E p).finsetCells) → raw ⊆ (J.biUnion fun p => (E p).finsetCells) →
    FiniteRegionTiling P (extrudedRegion movie time height ((J.biUnion fun p => (E p).finsetCells) \ raw)) →
    J.card + S.card ≤ carrierCount →
    SingletonParkedPhasePlan P M movie r.1 A time height window.start window.n
      (@Finset.univ spine.key spine.finite) (fun p => (spine.W p).reindex (actualSpineNativeEquiv movie r.1).symm) J E physical raw S clip upper minimum nativeCount carrierCount oldBound oldClear C mesh ∧
    FiniteRegionTiling (deleteAxisPalette P movie)
      (((phaseCapCells A r.1 window.start window.finish ∪
        (@Finset.univ spine.key spine.finite).biUnion (fun p => ((spine.W p).reindex (actualSpineNativeEquiv movie r.1).symm).finsetCells)) \ physical) \ (J.biUnion fun p => (E p).finsetCells)) := by
  let eMovie := phaseMovieFirstEquiv movie r.1
  let f := phaseLateralEquiv movie r.1 eMovie (phaseMovieFirstEquiv_spec movie r.1)
  let e := phaseNativeFirstEquiv r.1 f
  let normalized := A.reindex e
  let padded := J.biUnion fun p => (E p).finsetCells
  intro hCount hGap hEPhase hE hEPair hClip hWalls hClipPair hClipE hCharge hPhysicalE hRaw hShell hCarrierCount
  rcases spine with ⟨ν, inst, F, hCard, hPositive, hClearance⟩
  letI : Fintype ν := inst
  let native : ν → HalfOpenLatticeBox 3 := fun p => (F p).reindex e.symm
  have inverse (B : HalfOpenLatticeBox 3) : (B.reindex e).reindex e.symm = B := by
    apply HalfOpenLatticeBox.ext <;> funext j
    all_goals simp only [HalfOpenLatticeBox.reindex, reindexSite_apply, Equiv.apply_symm_apply]
  have hGapZ : (3 * mesh + 3 * C + 1 + oldClear : ℤ) ≤ earlyGap := by exact_mod_cast hGap
  have hENat : 3 * C + 1 ≤ earlyGap := (show 3 * C + 1 ≤ 3 * mesh + 3 * C + 1 + oldClear by omega).trans hGap
  have hEZ : 3 * (C : ℤ) + 1 ≤ earlyGap := by exact_mod_cast hENat
  have hNativeE (p : ε) (hp : p ∈ J) (q : ν) :
      (E p).SeparatedBy (native q) (3 * (C : ℤ) + 1) := by
    have h := (hClearance (.inl p) (Finset.inl_mem_disjSum.mpr hp) q).reindex e.symm
    change (native q).SeparatedBy (((E p).reindex e).reindex e.symm) (earlyGap : ℤ) at h
    rw [inverse] at h
    exact h.symm.lower_gap hEZ
  have hNativeClip (p : τ) (hp : p ∈ S) (q : ν) :
      (clip p).footprint.SeparatedBy (native q) (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1 + (oldClear : ℤ)) := by
    have h := (hClearance (.inr p) (Finset.inr_mem_disjSum.mpr hp) q).reindex e.symm
    change (native q).SeparatedBy (((clip p).footprint.reindex e).reindex e.symm) (earlyGap : ℤ) at h
    rw [inverse] at h
    exact h.symm.lower_gap (by push_cast at hGapZ; exact hGapZ)
  exact PositivePhaseSpine.nativeFirst_singletonPlan hP M hM movie A r pad window time
    height minimum nativeCount carrierCount oldBound oldClear C mesh fine hC hFine hDiv hTime hLateral hA
    F physical raw J E S clip upper hPositive hEPhase hE hEPair hNativeE hClip hWalls
    hClipPair hClipE hNativeClip hCharge hPhysicalE hRaw hShell (hCard.trans hCount) hCarrierCount

end ContinuousRectangleTilings

end

/-! The actual counted spine and target-block geometry for one middle
collector phase. All foreign keys are original continuing/terminal tags.
The only supplied positive patch restores real grouped physical rooms;
the native cap-and-middle filler itself is constructed by the spine. -/

set_option autoImplicit false
set_option maxHeartbeats 20000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

theorem ControlledMiddleContinuingCatalogue.exists_activeSingletonPhase_p2mProof_b41b771a88c1
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ε υ τ : Type} [Fintype υ] (movie : Fin 4) (A : HalfOpenLatticeBox 3)
    (I : Finset ε) (raw : ε → HalfOpenLatticeBox 3) (own helper : ε → Fin 3)
    (boxes : υ → HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool)
    (r : CollectorPhaseGroup M) (pad : ℕ) (window : SelectedLiteralPhaseWindow A r pad)
    (time : ℤ) (height C mesh fine registeredGap loss bound earlyGap : ℕ)
    (D : ControlledMiddleContinuingCatalogue P M movie A I raw own
      (Finset.univ.disjSum (S.filter (fun p => (clip p).phaseGroup = r))) (Sum.elim boxes (fun p => (clip p).footprint)) r window time height
      C fine registeredGap loss bound earlyGap)
    (minimum spineMinimum capMinimum physicalBound spineNativeCount spineForeignCount
      nativeCount carrierCount oldBound oldClear : ℕ) (guard width normalSize : ℤ)
    (hC : 0 < C) (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (hLateral : ∀ j ≠ r.1, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j)
    (hOrder : ∀ j, A.lower j ≤ A.upper j)
    (solve : ProjectedPhaseSpineAt (phaseNativePalette P movie r.1) M fine spineMinimum capMinimum
      physicalBound (max (bound + loss + loss) oldBound) (pad + (M : ℕ)) spineNativeCount spineForeignCount
      earlyGap guard width normalSize)
    (hSourceCount : Fintype.card υ ≤ spineNativeCount)
    (hForeignCount : I.card + S.card ≤ spineForeignCount)
    (hNativeCount : 8 * (spineNativeCount + 8) + 1 + spineNativeCount + 32 ≤ nativeCount)
    (hCarrierCount : I.card + S.card ≤ carrierCount) (hPad : capMinimum ≤ pad)
    (hGap : 3 * mesh + 3 * C + 1 + oldClear ≤ earlyGap)
    (hRegisteredGuard : guard ≤ (registeredGap : ℤ))
    (hRegisteredClip : 3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) ≤ registeredGap)
    (hRegisteredZero : (0 : ℤ) ≤ registeredGap)
    (hNormal : normalSize ≤ window.finish - window.start)
    (hTransverse : ∀ j ≠ r.1, width ≤ A.upper j - A.lower j)
    (hBoxNest : ∀ i, (boxes i).IsNestedIn A)
    (hBoxSize : ∀ i j, (spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
      (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ))
    (hBoxWalls : ∀ i j, ((boxes i).lower j = A.lower j ∨ guard ≤ (boxes i).lower j - A.lower j) ∧
      ((boxes i).upper j = A.upper j ∨ guard ≤ A.upper j - (boxes i).upper j))
    (hBoxPair : Pairwise fun i k => (boxes i).SeparatedBy (boxes k) guard)
    (hBoxClip : ∀ i p, p ∈ (S.filter (fun p => (clip p).phaseGroup = r)) → (boxes i).SeparatedBy (clip p).footprint guard)
    (hClip : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), (clip p).footprint.IsNestedIn A ∧
      (time ≤ (clip p).start ∧ (clip p).start + ((clip p).width : ℤ) ≤ time + (height : ℤ)) ∧
      (if upper p then (clip p).start + ((clip p).width : ℤ) = time + (height : ℤ) else (clip p).start = time) ∧
      (minimum ≤ (clip p).width ∧ (clip p).width ≤ oldBound) ∧
      (∀ j ≠ (clip p).normal, (minimum : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j ∧
        (clip p).footprint.upper j - (clip p).footprint.lower j ≤ (oldBound : ℤ)) ∧
      (∀ j ≠ (clip p).normal, A.lower j + (oldClear : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j))
    (hClipWalls : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ)))
    (hClipSpineWalls : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), ∀ j ≠ (clip p).normal,
      A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (hClipPair : ((S.filter (fun p => (clip p).phaseGroup = r)) : Set τ).Pairwise fun p q => upper p = upper q →
      (clip p).footprint.SeparatedBy (clip q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ)))
    (hPhysicalSub : physical ⊆ Finset.univ.biUnion (fun i => (boxes i).finsetCells))
    (hPatch : FiniteRegionTiling (deleteAxisPalette P movie)
      ((Finset.univ.biUnion fun i => (boxes i).finsetCells) \ physical))
    (hCharge : finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0)
    (hHelper : ∀ p ∈ I, helper p ≠ r.1 ∧
      (M : ℤ) ∣ (D.data.E p).upper (helper p) - (D.data.E p).lower (helper p)) :
    ∃ F : SingletonParkedCollectorPhase P M movie A physical (I.biUnion fun p => (raw p).finsetCells)
      S clip upper time height r minimum nativeCount carrierCount oldBound oldClear C mesh,
      FiniteRegionTiling (deleteAxisPalette P movie) F.nativeComplement := by
  let T := (S.filter (fun p => (clip p).phaseGroup = r))
  let e := phaseNativeCoordinates movie r.1
  let grouped := Finset.univ.biUnion (fun i => (boxes i).finsetCells)
  let outside := I.biUnion (fun p => (D.data.E p).finsetCells)
  have h0 : e 0 = r.1 := phaseNativeCoordinates_zero movie r.1
  have hOldE (i : υ) (p : ε) (hp : p ∈ I) : (boxes i).SeparatedBy (D.data.E p) guard :=
    (D.data.avoids p hp (.inl i) (Finset.inl_mem_disjSum.mpr (Finset.mem_univ i))).symm.lower_gap hRegisteredGuard
  have hPairE : (I : Set ε).Pairwise fun p q => (D.data.E p).SeparatedBy (D.data.E q) 1 := by
    intro p hp q hq hne
    exact (D.data.pair hp hq hne).lower_gap (by have hc := Int.natCast_nonneg C; omega)
  have hEndWidth (p : τ) (hp : p ∈ T) (j : Fin 3) (hj : j ≠ (clip p).normal) :
      (clip p).footprint.upper j - (clip p).footprint.lower j ≤ ((max (bound + loss + loss) oldBound : ℕ) : ℤ) :=
    ((hClip p hp).2.2.2.2.1 j hj).2.trans (Int.ofNat_le.mpr (le_max_right _ _))
  have inputs := projectedPhaseInputs_of_collectorForeign A boxes I D.data.E T (fun p => (clip p).footprint)
    (fun p => (clip p).normal) r.1 e h0 own helper window.start window.finish A.lower M fine spineMinimum
    physicalBound (max (bound + loss + loss) oldBound) earlyGap guard width normalSize hOrder
    window.startInside window.finishInside (window.finishPhase.trans window.startPhase.symm) hNormal hTransverse
    hBoxNest hBoxSize hBoxWalls hBoxPair hOldE hBoxClip (fun p hp => (D.data.phased p hp).1)
    (fun p hp => (hClip p hp).1)
    (fun p hp j hj => (D.short_width p hp j hj).trans (Int.ofNat_le.mpr (le_max_left _ _)))
    hEndWidth D.short_walls hClipSpineWalls hHelper hPairE D.data.grid D.cap
  obtain ⟨_, _, _, hCapLo, hCapHi, hCaps⟩ := window.reindexedCapReadback e h0
  have hCap (b : Bool) : phaseCapSideDepth (A.reindex e) window.start window.finish b = 0 ∨
      capMinimum ≤ phaseCapSideDepth (A.reindex e) window.start window.finish b :=
    (hCaps b).imp_right (hPad.trans ·)
  have hGroupedIn : grouped ⊆ A.finsetCells := by
    intro u hu
    obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hu
    exact (hBoxNest i).finsetCells_subset hu
  have hAway : Disjoint outside grouped := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp
      ((D.data.avoids p hp (.inl i) (Finset.inl_mem_disjSum.mpr (Finset.mem_univ i))).disjoint_finsetCells hRegisteredZero) hu hv
  have hGroupedCharge := grouped_physical_complement_charge_zero hPhysicalSub hGroupedIn hCharge hPatch
  have hNorm := (finiteRegionCharge_reindex_zero_iff e (deleteAxisPalette P movie) (A.finsetCells \ grouped)).mpr hGroupedCharge
  rw [reindexRegion_sdiff, ← HalfOpenLatticeBox.reindex_finsetCells, ← collectorPhaseRaw_reindex e boxes] at hNorm
  have hRegistryCount : (I.disjSum T).card ≤ spineForeignCount := by
    rw [Finset.card_disjSum]
    exact (Nat.add_le_add_left (Finset.card_filter_le S _) I.card).trans hForeignCount
  obtain ⟨H⟩ := solve (A.reindex e) (fun i => (boxes i).reindex e) (I.disjSum T) (I.disjSum ∅)
    (collectorPhaseForeign e D.data.E (fun p => (clip p).footprint))
    (collectorPhaseForeignNormal e own (fun p => (clip p).normal))
    (Sum.elim (fun p => e.symm (helper p)) (fun _ => 0)) window.start window.finish (A.reindex e).lower
    hSourceCount hRegistryCount hCap hCapLo hCapHi inputs hNorm
  rw [collectorPhaseRaw_reindex, collectorPhaseForeign_reserved] at H
  have hpSub : reindexRegion e physical ⊆ reindexRegion e grouped := Finset.map_subset_map.mpr hPhysicalSub
  have hpAway : Disjoint (reindexRegion e outside) (reindexRegion e grouped) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp hAway ((mem_reindexRegion _ _ _).mp hu) ((mem_reindexRegion _ _ _).mp hv)
  have hpPatch := hPatch.reindex e
  rw [reindexRegion_sdiff] at hpPatch
  let H' := H.restore_physical hpSub hpAway hpPatch
  have hPhysicalE (p : ε) (hp : p ∈ I) : Disjoint physical (D.data.E p).finsetCells := by
    exact (hAway.mono_right hPhysicalSub).symm.mono_right (Finset.subset_biUnion_of_mem (fun p => (D.data.E p).finsetCells) hp)
  have hClipE (p : τ) (hp : p ∈ T) (q : ε) (hq : q ∈ I) :
      (clip p).footprint.SeparatedBy (D.data.E q)
        (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ)) :=
    (D.data.avoids q hq (.inr p) (Finset.inr_mem_disjSum.mpr hp)).symm.lower_gap hRegisteredClip
  obtain ⟨plan, hWrap⟩ := H'.nativeFirst_singletonPlan hP M hM movie A r pad window time height minimum
    nativeCount carrierCount oldBound oldClear C mesh fine hC hFine hDiv hTime hLateral hOrder
    physical (I.biUnion fun p => (raw p).finsetCells) I D.data.E T clip upper
    (8 * (spineNativeCount + 8) + 1 + spineNativeCount + 32) earlyGap hNativeCount hGap D.data.phased
    D.data.targetGeometry D.data.pair hClip hClipWalls hClipPair hClipE hCharge hPhysicalE D.data.raw_subset
    D.data.shell ((Nat.add_le_add_left (Finset.card_filter_le S _) I.card).trans hCarrierCount)
  have planFull := plan.extend_terminalSet (window.active_terminalFilter S clip) hCarrierCount
  exact ⟨planFull.asCollectorPhase, planFull.asCollectorPhase_positive hWrap⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ControlledMiddleContinuingCatalogue.exists_activeSingletonPhase_p2mProof_b41b771a88c1 := @ContinuousRectangleTilings.ControlledMiddleContinuingCatalogue.exists_activeSingletonPhase_p2mProof_b41b771a88c1
