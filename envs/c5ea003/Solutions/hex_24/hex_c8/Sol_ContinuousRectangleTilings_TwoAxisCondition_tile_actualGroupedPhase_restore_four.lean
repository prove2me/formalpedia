-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.tile_actualGroupedPhase_restore_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:55:15.199946+00:00
-- url     : https://prove2.me/submissions/85fff45c-85ca-47d4-ad02-21fec2646a12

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
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_e2.hex_04.Def_RectangleTilingsActualPhaseStationaryCatalogue
import Definitions.hex_79.hex_99.Def_RectangleTilingsReindexFiniteCharge
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_e1.hex_08.Def_RectangleTilingsGroupedTargetBlockFamily
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_81.hex_af.Def_RectangleTilingsGroupedTargetBlockSolver
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Theorems.hex_c0.hex_4c.Thm_ContinuousRectangleTilings_TwoAxisCondition_finish_phaseCollector_with_caps_four
import Theorems.hex_a6.hex_56.Thm_ContinuousRectangleTilings_TwoAxisCondition_tile_literalPhase_of_stationarySlices_four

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

/-! Widen several transverse coordinates while keeping two periodic
coordinates fixed. Every added shell has an exact positive tiling. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace ContinuousRectangleTilings

theorem FiniteRegionTiling.tile_nested_shells {P : Finset (Box 4)} {U V W : Finset (Site 4)}
    (hUV : U ⊆ V) (hVW : V ⊆ W)
    (h₁ : FiniteRegionTiling P (V \ U)) (h₂ : FiniteRegionTiling P (W \ V)) :
    FiniteRegionTiling P (W \ U) := by
  have hApart : Disjoint (V \ U) (W \ V) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp hu).1
  have hCover : (V \ U) ∪ (W \ V) = W \ U := by
    ext u
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨hV, hU⟩ := Finset.mem_sdiff.mp hu
        exact Finset.mem_sdiff.mpr ⟨hVW hV, hU⟩
      · obtain ⟨hW, hV⟩ := Finset.mem_sdiff.mp hu
        exact Finset.mem_sdiff.mpr ⟨hW, fun hU => hV (hUV hU)⟩
    · intro hu
      obtain ⟨hW, hU⟩ := Finset.mem_sdiff.mp hu
      by_cases hV : u ∈ V
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hV, hU⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hW, hV⟩)
  exact hCover ▸ h₁.union h₂ hApart



end ContinuousRectangleTilings

/-! Restore the positive shells around the actual foreign omissions after
the common collector complement is tiled. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.FiniteRegionTiling

theorem restore_foreign_padding {P : Finset (Box 4)}
    {full retained raw padded : Finset (Site 4)} (hRaw : raw ⊆ padded)
    (hPadded : retained ∪ padded ⊆ full) (hAway : Disjoint padded retained)
    (hShell : FiniteRegionTiling P (padded \ raw))
    (hExterior : FiniteRegionTiling P (full \ (retained ∪ padded))) :
    FiniteRegionTiling P (full \ (retained ∪ raw)) := by
  have hSplit : (retained ∪ padded) \ (retained ∪ raw) = padded \ raw := by
    ext u
    constructor
    · intro hu
      obtain ⟨hU, hN⟩ := Finset.mem_sdiff.mp hu
      refine Finset.mem_sdiff.mpr ⟨?_, fun h => hN (Finset.mem_union_right _ h)⟩
      rcases Finset.mem_union.mp hU with hr | hp
      · exact (hN (Finset.mem_union_left _ hr)).elim
      · exact hp
    · intro hu
      obtain ⟨hp, hN⟩ := Finset.mem_sdiff.mp hu
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hp, ?_⟩
      intro h
      rcases Finset.mem_union.mp h with hr | hv
      · exact Finset.disjoint_left.mp hAway hp hr
      · exact hN hv
  exact tile_nested_shells (Finset.union_subset_union_right hRaw) hPadded
    (hSplit.symm ▸ hShell) hExterior

end ContinuousRectangleTilings.FiniteRegionTiling

/-! Projection of the actual stationary boxes through the active
transport direction preserves all lateral geometry. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem projectedLatticeBox_phaseNormalClip_eq (B : HalfOpenLatticeBox 4) (i : Fin 4) (a b : ℤ) :
    projectedLatticeBox (phaseNormalClip B i a b) i = projectedLatticeBox B i := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [projectedLatticeBox, Fin.removeNth, phaseNormalClip, HalfOpenLatticeBox.axisSlab]










end ContinuousRectangleTilings

end

/-! A continuing plate's intersection with either actual processor cap
is neutral in the movie-projected palette. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.phaseCap_inter_periodicPlate_zero_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (A B : HalfOpenLatticeBox 3) (axis helper : Fin 3) (hAxes : helper ≠ axis)
    (start finish : ℤ) (hWindow : start ≤ finish)
    (hNest : B.IsNestedIn A) (hPeriod : (M : ℤ) ∣ B.upper helper - B.lower helper) :
    finiteRegionCharge P (phaseCapCells A axis start finish ∩ B.finsetCells) = 0 := by
  let lo := max (B.lower axis) (min start (B.upper axis))
  let hi := min (B.upper axis) (max finish (B.lower axis))
  let L := B.axisSlab axis (B.lower axis) lo
  let R := B.axisSlab axis hi (B.upper axis)
  have hL : Disjoint L.finsetCells R.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have h := (B.mem_axisSlab_finsetCells axis _ _ u).mp hu
    have k := (B.mem_axisSlab_finsetCells axis _ _ u).mp hv
    have hOrd := (hNest axis).2.1
    dsimp only [lo, hi] at h k
    omega
  have hRead : phaseCapCells A axis start finish ∩ B.finsetCells = L.finsetCells ∪ R.finsetCells := by
    ext u
    rw [Finset.mem_inter, Finset.mem_union]
    simp only [phaseCapCells, Finset.mem_union, L, R, HalfOpenLatticeBox.mem_axisSlab_finsetCells]
    constructor
    · rintro ⟨hCap, hB⟩
      have hb := (B.mem_finsetCells_iff u).mp hB
      rcases hCap with h | h
      · refine Or.inl ⟨(hb axis).1, ?_, fun j _ => hb j⟩
        have hs := h.2.1
        have hu := (hb axis).2
        dsimp only [lo]
        omega
      · refine Or.inr ⟨?_, (hb axis).2, fun j _ => hb j⟩
        have hs := h.1
        have hu := (hb axis).1
        dsimp only [hi]
        omega
    · rintro (h | h)
      · have hs : u axis < start := by dsimp only [lo] at h; omega
        have hbu : u axis < B.upper axis := by dsimp only [lo] at h; omega
        have hB : u ∈ B.finsetCells := (B.mem_finsetCells_iff u).mpr (fun j => by
          by_cases hj : j = axis
          · subst j
            exact ⟨h.1, hbu⟩
          · exact h.2.2 j hj)
        have hA := (A.mem_finsetCells_iff u).mp (hNest.finsetCells_subset hB)
        exact ⟨Or.inl ⟨(hA axis).1, hs, fun j _ => hA j⟩, hB⟩
      · have hs : finish ≤ u axis := by dsimp only [hi] at h; omega
        have hbl : B.lower axis ≤ u axis := by dsimp only [hi] at h; omega
        have hB : u ∈ B.finsetCells := (B.mem_finsetCells_iff u).mpr (fun j => by
          by_cases hj : j = axis
          · subst j
            exact ⟨hbl, h.2.1⟩
          · exact h.2.2 j hj)
        have hA := (A.mem_finsetCells_iff u).mp (hNest.finsetCells_subset hB)
        exact ⟨Or.inr ⟨hs, (hA axis).2, fun j _ => hA j⟩, hB⟩
  have hOrdL (j : Fin 3) : L.lower j ≤ L.upper j := by
    by_cases hj : j = axis
    · subst j
      simp only [L, HalfOpenLatticeBox.axisSlab, Function.update_self]
      exact le_max_left _ _
    · simpa only [L, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using (hNest j).2.1
  have hOrdR (j : Fin 3) : R.lower j ≤ R.upper j := by
    by_cases hj : j = axis
    · subst j
      simp only [R, HalfOpenLatticeBox.axisSlab, Function.update_self]
      exact min_le_left _ _
    · simpa only [R, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using (hNest j).2.1
  have hPL : (M : ℤ) ∣ L.upper helper - L.lower helper := by
    simpa only [L, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hAxes] using hPeriod
  have hPR : (M : ℤ) ∣ R.upper helper - R.lower helper := by
    simpa only [R, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hAxes] using hPeriod
  rw [hRead, finiteRegionCharge_union _ _ _ hL, hP.finiteRegionCharge_periodicSide_three M hM L hOrdL helper hPL,
    hP.finiteRegionCharge_periodicSide_three M hM R hOrdR helper hPR, zero_add]

theorem TwoAxisCondition.phaseWrapper_inter_periodicPlateFamily_zero_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    {ι : Type} (A : HalfOpenLatticeBox 3) (E : ι → HalfOpenLatticeBox 3) (I : Finset ι)
    (axis : Fin 3) (start finish : ℤ) (hWindow : start ≤ finish) (middle : Finset (Site 3))
    (hNest : ∀ p ∈ I, (E p).IsNestedIn A)
    (hPeriods : ∀ p ∈ I, ∃ j ≠ axis, (M : ℤ) ∣ (E p).upper j - (E p).lower j)
    (hDis : (I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells)
    (hGap : Disjoint middle (I.biUnion fun p => (E p).finsetCells)) :
    finiteRegionCharge P ((phaseCapCells A axis start finish ∪ middle) ∩ (I.biUnion fun p => (E p).finsetCells)) = 0 := by
  classical
  let cap := phaseCapCells A axis start finish
  have hExact : (cap ∪ middle) ∩ (I.biUnion fun p => (E p).finsetCells) =
      I.biUnion (fun p => cap ∩ (E p).finsetCells) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨h | h, ⟨p, hp, hv⟩⟩
      · exact ⟨p, hp, h, hv⟩
      · exact (Finset.disjoint_left.mp hGap h (Finset.mem_biUnion.mpr ⟨p, hp, hv⟩)).elim
    · rintro ⟨p, hp, h, hv⟩
      exact ⟨Or.inl h, p, hp, hv⟩
  rw [hExact]
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion (by
    intro p hp q hq hn
    exact (hDis hp hq hn).mono Finset.inter_subset_right Finset.inter_subset_right)]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨j, hj, hDiv⟩ := hPeriods p hp
  exact hP.phaseCap_inter_periodicPlate_zero_three M hM A (E p) axis j hj start finish hWindow (hNest p hp) hDiv

end ContinuousRectangleTilings

end

/-! Join a literal positive movie wrapper to the projected phase
blocks, retaining the original physical columns and old channels. -/

set_option autoImplicit false
set_option maxHeartbeats 4250000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.tile_literalWrappedPhase_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι κ ρ : Type} (I : Finset ι) (C : ι → HalfOpenLatticeBox 3)
    (A : HalfOpenLatticeBox 3) (movie : Fin 4) (axis : Fin 3)
    (time : ℤ) (height : ℕ) (hHeight : (M : ℕ) ∣ height)
    (start : ℤ) (n : ℕ) (hStart : A.lower axis ≤ start)
    (hFinish : start + ((n * (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis)
    (hOrdered : ∀ j, A.lower j ≤ A.upper j)
    (middle physical : Finset (Site 3)) (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3)
    (S : Finset κ) (clip : κ → PeriodicMovieClip M movie) :
    let target := movie.succAbove axis
    let finish := start + ((n * (M : ℕ) : ℕ) : ℤ)
    let ambient := extrudedBox movie time height A
    let lifted (p : ι) := extrudedBox movie time height (C p)
    let lower (p : ι) := max start ((lifted p).lower target)
    let upper (p : ι) := min finish ((lifted p).upper target)
    let projected (p : ι) := projectedLatticeBox (phaseNormalClip (lifted p) target start finish) target
    let wrapper := phaseCapCells A axis start finish ∪ middle
    let foreign := J.biUnion (fun p => (E p).finsetCells)
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]
    let terminal := group.biUnion (fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells)
    let z (k : ℕ) := start + ((k * (M : ℕ) : ℕ) : ℤ)
    let oldAt (k : ℕ) := I.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ upper p
    let terminalAt (k : ℕ) := group.filter fun p => (clip p).normalStart ≤ z k ∧
      z k < (clip p).normalStart + ((clip p).normalLength : ℤ)
    let free (k : ℕ) := (projectedLatticeBox ambient target).finsetCells \ (oldAt k).biUnion (fun p => (projected p).finsetCells)
    let ports (k : ℕ) := (terminalAt k).biUnion (fun p => (clip p).crossSection)
    middle ⊆ (A.axisSlab axis start finish).finsetCells →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
    physical ⊆ wrapper →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    Disjoint physical foreign →
    (∀ p ∈ J, (E p).IsNestedIn A) →
    (∀ p ∈ J, ∃ j ≠ axis, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    ((J : Set ρ).PairwiseDisjoint fun p => (E p).finsetCells) →
    Disjoint middle foreign →
    (I.biUnion fun p => (C p).finsetCells) = wrapper ∪ foreign →
    (∀ p ∈ I, lower p ≡ start [ZMOD (M : ℤ)] ∧ upper p ≡ start [ZMOD (M : ℤ)]) →
    ((S : Set κ).PairwiseDisjoint fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) →
    finiteRegionCharge P (S.biUnion fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) = 0 →
    terminal ⊆ extrudedRegion movie time height (A.finsetCells \ (wrapper ∪ foreign)) →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ foreign) →
    (∀ k < n, finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target) (free k \ ports k) = 0 →
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P target) (free k \ ports k)) →
    FiniteRegionTiling P (ambient.finsetCells \
      ((terminal ∪ extrudedRegion movie time height foreign) ∪ extrudedRegion movie time height physical)) := by
  classical
  intro target finish ambient lifted lower upper projected wrapper foreign group terminal z oldAt terminalAt free ports
    hMid hMidQ hPhys hRaw hPF hNest hPeriod hApart hMF hCatalogue hAligned hClips hCharge hFit hWrap hFill
  let Q := ContinuousRectangleTilings.deleteAxisPalette P movie
  have hQM (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  have hWin : start ≤ finish := by
    dsimp only [finish]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hCollision : finiteRegionCharge Q (wrapper ∩ foreign) = 0 :=
    (hP.deleteAxisPalette movie).phaseWrapper_inter_periodicPlateFamily_zero_three M hQM A E J
      axis start finish hWin middle hNest hPeriod hApart hMF
  have hDirect : Disjoint terminal (extrudedRegion movie time height wrapper) := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hv
    have hN := (mem_extrudedRegion movie time height _ u).mp (hFit hu)
    have hW := (mem_extrudedRegion movie time height _ u).mp hv
    exact (Finset.mem_sdiff.mp hN.2.2).2 (Finset.mem_union_left _ hW.2.2)
  have hStrip := hP.tile_literalPhase_of_stationarySlices_four M hM I C A movie axis time height hHeight
    start n hStart hFinish S clip hAligned hClips hCharge (by rwa [hCatalogue]) hFill
  change FiniteRegionTiling P (extrudedRegion target start (n * (M : ℕ))
    (projectedLatticeBox ambient target).finsetCells \
      ((extrudedRegion movie time height (I.biUnion fun p => (C p).finsetCells)).filter
        (fun u => start ≤ u target ∧ u target < finish) ∪ terminal)) at hStrip
  rw [hCatalogue] at hStrip
  exact hP.finish_phaseCollector_with_caps_four movie axis M hM A time height hHeight start n hStart hFinish
    hOrdered middle physical foreign terminal hMid hMidQ hPhys hRaw hPF hCollision hDirect (fun _ => hWrap) hStrip

end ContinuousRectangleTilings

end

/-! The stationary catalogue used by the phase solver has two real caps,
the actual middle wrapper primitives, and the aligned continuing plates. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem phaseStationaryCatalogue_union {ι ρ : Type} (A : HalfOpenLatticeBox 3) (axis : Fin 3)
    (lo hi : ℤ) (I : Finset ι) (middle : ι → HalfOpenLatticeBox 3) (J : Finset ρ)
    (foreign : ρ → HalfOpenLatticeBox 3) :
    let all := (Finset.univ.disjSum I).disjSum J
    let C := phaseStationaryCatalogue A axis lo hi middle foreign
    (all.biUnion fun p => (C p).finsetCells) =
      (phaseCapCells A axis lo hi ∪ I.biUnion (fun p => (middle p).finsetCells)) ∪
        J.biUnion (fun p => (foreign p).finsetCells) := by
  intro all C
  ext u
  dsimp only [all, C]
  simp only [Finset.mem_biUnion, Finset.mem_disjSum, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨v, (⟨p, (⟨side, hs⟩ | ⟨i, hi', hs⟩), rfl⟩ | ⟨r, hr, rfl⟩), hu⟩
    · subst p
      left
      left
      cases side
      · exact Finset.mem_union_left _ hu
      · exact Finset.mem_union_right _ hu
    · subst p
      exact Or.inl (Or.inr ⟨i, hi', hu⟩)
    · exact Or.inr ⟨r, hr, hu⟩
  · rintro ((hcap | ⟨i, hi', hu⟩) | ⟨r, hr, hu⟩)
    · rcases Finset.mem_union.mp hcap with hl | hr
      · exact ⟨.inl (.inl false), Or.inl ⟨.inl false, Or.inl ⟨false, rfl⟩, rfl⟩, hl⟩
      · exact ⟨.inl (.inl true), Or.inl ⟨.inl true, Or.inl ⟨true, rfl⟩, rfl⟩, hr⟩
    · exact ⟨.inl (.inr i), Or.inl ⟨.inr i, Or.inr ⟨i, hi', rfl⟩, rfl⟩, hu⟩
    · exact ⟨.inr r, Or.inr ⟨r, hr, rfl⟩, hu⟩

theorem phaseStationaryCatalogue_aligned {ι ρ : Type} (A : HalfOpenLatticeBox 3) (axis : Fin 3)
    (lo hi : ℤ) (M : ℕ+) (I : Finset ι) (middle : ι → HalfOpenLatticeBox 3) (J : Finset ρ)
    (foreign : ρ → HalfOpenLatticeBox 3)
    (hLo : A.lower axis ≤ lo) (hHi : hi ≤ A.upper axis) (hOrder : lo ≤ hi)
    (hPer : hi ≡ lo [ZMOD (M : ℤ)])
    (hMiddle : ∀ p ∈ I,
      lo ≤ (middle p).lower axis ∧ (middle p).upper axis ≤ hi ∧
      (middle p).lower axis ≡ lo [ZMOD (M : ℤ)] ∧
      (middle p).upper axis ≡ lo [ZMOD (M : ℤ)])
    (hForeign : ∀ p ∈ J, max lo ((foreign p).lower axis) ≡ lo [ZMOD (M : ℤ)] ∧
      min hi ((foreign p).upper axis) ≡ lo [ZMOD (M : ℤ)]) :
    let all := (Finset.univ.disjSum I).disjSum J
    let C := phaseStationaryCatalogue A axis lo hi middle foreign
    ∀ p ∈ all, max lo ((C p).lower axis) ≡ lo [ZMOD (M : ℤ)] ∧
      min hi ((C p).upper axis) ≡ lo [ZMOD (M : ℤ)] := by
  intro all C p hp
  dsimp only [all] at hp
  rcases Finset.mem_disjSum.mp hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · rcases Finset.mem_disjSum.mp hq with ⟨side, _, rfl⟩ | ⟨i, hi', rfl⟩
    · cases side
      · change max lo ((A.axisSlab axis (A.lower axis) lo).lower axis) ≡ lo [ZMOD (M : ℤ)] ∧
          min hi ((A.axisSlab axis (A.lower axis) lo).upper axis) ≡ lo [ZMOD (M : ℤ)]
        simp only [HalfOpenLatticeBox.axisSlab, Function.update_self, max_eq_left hLo, min_eq_right hOrder]
        exact ⟨Int.ModEq.refl _, Int.ModEq.refl _⟩
      · change max lo ((A.axisSlab axis hi (A.upper axis)).lower axis) ≡ lo [ZMOD (M : ℤ)] ∧
          min hi ((A.axisSlab axis hi (A.upper axis)).upper axis) ≡ lo [ZMOD (M : ℤ)]
        simp only [HalfOpenLatticeBox.axisSlab, Function.update_self, max_eq_right hOrder, min_eq_left hHi]
        exact ⟨hPer, hPer⟩
    · obtain ⟨hl, hu, hp, hq⟩ := hMiddle i hi'
      change max lo ((middle i).lower axis) ≡ lo [ZMOD (M : ℤ)] ∧
        min hi ((middle i).upper axis) ≡ lo [ZMOD (M : ℤ)]
      rw [max_eq_right hl, min_eq_right hu]
      exact ⟨hp, hq⟩
  · exact hForeign q hq

theorem phaseStationaryCatalogue_aligned_lifted {ι ρ : Type} (A : HalfOpenLatticeBox 3)
    (movie : Fin 4) (axis : Fin 3) (time : ℤ) (height : ℕ)
    (lo hi : ℤ) (M : ℕ+) (I : Finset ι) (middle : ι → HalfOpenLatticeBox 3) (J : Finset ρ)
    (foreign : ρ → HalfOpenLatticeBox 3)
    (hLo : A.lower axis ≤ lo) (hHi : hi ≤ A.upper axis) (hOrder : lo ≤ hi)
    (hPer : hi ≡ lo [ZMOD (M : ℤ)])
    (hMiddle : ∀ p ∈ I,
      lo ≤ (middle p).lower axis ∧ (middle p).upper axis ≤ hi ∧
      (middle p).lower axis ≡ lo [ZMOD (M : ℤ)] ∧
      (middle p).upper axis ≡ lo [ZMOD (M : ℤ)])
    (hForeign : ∀ p ∈ J, max lo ((foreign p).lower axis) ≡ lo [ZMOD (M : ℤ)] ∧
      min hi ((foreign p).upper axis) ≡ lo [ZMOD (M : ℤ)]) :
    let all := (Finset.univ.disjSum I).disjSum J
    let C := phaseStationaryCatalogue A axis lo hi middle foreign
    let lift := fun p => extrudedBox movie time height (C p)
    ∀ p ∈ all, max lo ((lift p).lower (movie.succAbove axis)) ≡ lo [ZMOD (M : ℤ)] ∧
      min hi ((lift p).upper (movie.succAbove axis)) ≡ lo [ZMOD (M : ℤ)] := by
  intro all C lift p hp
  simpa only [lift, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using
    phaseStationaryCatalogue_aligned A axis lo hi M I middle J foreign hLo hHi hOrder hPer hMiddle hForeign p hp

end ContinuousRectangleTilings

end

/-! Each full target-normal block sees exactly the middle primitives
and continuing plates occupying that block. The two caps do not enter. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem phaseStationaryCatalogue_active_readback {ι ρ : Type} (A : HalfOpenLatticeBox 3)
    (movie : Fin 4) (axis : Fin 3) (time : ℤ) (height : ℕ)
    (lo hi z period : ℤ) (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
    (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3)
    (hPeriod : 0 < period) (hz : lo ≤ z) (hz' : z + period ≤ hi) :
    let target := movie.succAbove axis
    let idx := (Finset.univ.disjSum I).disjSum J
    let C := phaseStationaryCatalogue A axis lo hi W E
    let lift (B : HalfOpenLatticeBox 3) := extrudedBox movie time height B
    let active := idx.filter fun p =>
      max lo ((lift (C p)).lower target) ≤ z ∧ z + period ≤ min hi ((lift (C p)).upper target)
    let project (B : HalfOpenLatticeBox 3) := (projectedLatticeBox (lift B) target).finsetCells
    let mid := I.filter fun p => (W p).lower axis ≤ z ∧ z + period ≤ (W p).upper axis
    let plates := J.filter fun p => (E p).lower axis ≤ z ∧ z + period ≤ (E p).upper axis
    (active.biUnion fun p => (projectedLatticeBox (phaseNormalClip (lift (C p)) target lo hi) target).finsetCells) =
      (mid.biUnion fun p => project (W p)) ∪ plates.biUnion (fun p => project (E p)) := by
  intro target idx C lift active project mid plates
  have hActive (p : (Bool ⊕ ι) ⊕ ρ) :
      p ∈ active ↔ p ∈ idx ∧ (C p).lower axis ≤ z ∧ z + period ≤ (C p).upper axis := by
    rw [Finset.mem_filter]
    simp only [lift, target, extrudedBox_transverse_lower, extrudedBox_transverse_upper, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨hp, ⟨_, hl⟩, _, hu⟩
      exact ⟨hp, hl, hu⟩
    · rintro ⟨hp, hl, hu⟩
      exact ⟨hp, ⟨hz, hl⟩, hz', hu⟩
  have hNoCap (s : Bool) : Sum.inl (Sum.inl s) ∉ active := by
    rw [hActive]
    rintro ⟨_, hl, hu⟩
    cases s
    · change z + period ≤ (A.axisSlab axis (A.lower axis) lo).upper axis at hu
      simp only [HalfOpenLatticeBox.axisSlab, Function.update_self] at hu
      omega
    · change (A.axisSlab axis hi (A.upper axis)).lower axis ≤ z at hl
      simp only [HalfOpenLatticeBox.axisSlab, Function.update_self] at hl
      omega
  have hMid (p : ι) : Sum.inl (Sum.inr p) ∈ active ↔ p ∈ mid := by
    rw [hActive, Finset.mem_filter]
    simp only [idx, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
    rfl
  have hForeign (p : ρ) : Sum.inr p ∈ active ↔ p ∈ plates := by
    rw [hActive, Finset.mem_filter]
    simp only [idx, Finset.inr_mem_disjSum]
    rfl
  simp only [projectedLatticeBox_phaseNormalClip_eq]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨((s | p) | r), hp, hu⟩
    · exact (hNoCap s hp).elim
    · exact Or.inl ⟨p, (hMid p).mp hp, hu⟩
    · exact Or.inr ⟨r, (hForeign r).mp hp, hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨r, hr, hu⟩)
    · exact ⟨.inl (.inr p), (hMid p).mpr hp, hu⟩
    · exact ⟨.inr r, (hForeign r).mpr hr, hu⟩

end ContinuousRectangleTilings

end

/-! Remove the temporary enlargements from an actual filled phase.
The remaining omissions are exactly the original stationary cells and
the actual terminal clips. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.FiniteRegionTiling

theorem restore_literalPhase_padding_four {P : Finset (Box 4)}
    (movie : Fin 4) (start : ℤ) (height : ℕ)
    (base physical raw padded : Finset (Site 3)) (terminal : Finset (Site 4))
    (hRaw : raw ⊆ padded) (hPhysical : physical ⊆ base) (hPadded : padded ⊆ base)
    (hFit : terminal ⊆ extrudedRegion movie start height (base \ (physical ∪ padded)))
    (hSeparate : Disjoint padded physical)
    (hShell : FiniteRegionTiling P (extrudedRegion movie start height (padded \ raw)))
    (hFill : FiniteRegionTiling P (extrudedRegion movie start height base \
      ((terminal ∪ extrudedRegion movie start height padded) ∪ extrudedRegion movie start height physical))) :
    FiniteRegionTiling P
      (extrudedRegion movie start height (base \ (physical ∪ raw)) \ terminal) := by
  let full := extrudedRegion movie start height base
  let native := extrudedRegion movie start height physical
  let inner := extrudedRegion movie start height raw
  let outer := extrudedRegion movie start height padded
  have hSubset {A B : Finset (Site 3)} (h : A ⊆ B) :
      extrudedRegion movie start height A ⊆ extrudedRegion movie start height B := by
    intro u hu
    obtain ⟨hl, hh, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, h hb⟩
  have hIn : terminal ⊆ full := hFit.trans (hSubset Finset.sdiff_subset)
  have hT : Disjoint outer terminal := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu ht
    have hA := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hB := (mem_extrudedRegion _ _ _ _ _).mp (hFit ht)
    exact (Finset.mem_sdiff.mp hB.2.2).2 (Finset.mem_union_right _ hA.2.2)
  have hN : Disjoint outer native := extrudedRegion_disjoint _ _ _ hSeparate
  have hRoom : (terminal ∪ native) ∪ outer ⊆ full :=
    Finset.union_subset (Finset.union_subset hIn (hSubset hPhysical)) (hSubset hPadded)
  have hSep : Disjoint outer (terminal ∪ native) := Finset.disjoint_union_right.mpr ⟨hT, hN⟩
  have hPad : FiniteRegionTiling P (outer \ inner) := by
    change FiniteRegionTiling P (extrudedRegion movie start height padded \ extrudedRegion movie start height raw)
    rwa [← extrudedRegion_sdiff_set]
  have hExt : FiniteRegionTiling P (full \ ((terminal ∪ native) ∪ outer)) := by
    change FiniteRegionTiling P (full \ ((terminal ∪ outer) ∪ native)) at hFill
    simpa only [Finset.union_right_comm] using hFill
  have hRestored := restore_foreign_padding (hSubset hRaw) hRoom hSep hPad hExt
  have hRegion : full \ ((terminal ∪ native) ∪ inner) =
      extrudedRegion movie start height (base \ (physical ∪ raw)) \ terminal := by
    rw [extrudedRegion_sdiff_set]
    have hUnion : extrudedRegion movie start height (physical ∪ raw) = native ∪ inner := by
      ext u
      simp only [native, inner, mem_extrudedRegion, Finset.mem_union]
      tauto
    rw [hUnion]
    change full \ ((terminal ∪ native) ∪ inner) = (full \ (native ∪ inner)) \ terminal
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  exact hRegion ▸ hRestored

end ContinuousRectangleTilings.FiniteRegionTiling

end

/-! Compose the actual cap and middle pieces, aligned continuing plates,
and exact grouped terminal blocks, then restore just the temporary pad. -/

set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.tile_actualGroupedPhase_restore_four_p2mProof_30cf97bc80fa
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (axis : Fin 3) (A : HalfOpenLatticeBox 3) (time : ℤ) (height : ℕ)
    (hHeight : (M : ℕ) ∣ height) (start : ℤ) (n : ℕ)
    (hStart : A.lower axis ≤ start)
    (hFinish : start + ((n * (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis)
    (hOrder : ∀ j, A.lower j ≤ A.upper j)
    {ι ρ κ : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
    (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3)
    (physical raw : Finset (Site 3)) (S : Finset κ) (clip : κ → PeriodicMovieClip M movie)
    {minimum nativeCount carrierCount oldCount oldBound oldClear C mesh frameBound : ℕ} :
    let target := movie.succAbove axis
    let e := phaseMovieFirstEquiv movie axis
    let ambient := extrudedBox movie time height A
    let base := (projectedLatticeBox ambient target).reindex e
    let finish := start + ((n * (M : ℕ) : ℕ) : ℤ)
    let middle := I.biUnion fun p => (W p).finsetCells
    let wrapper := phaseCapCells A axis start finish ∪ middle
    let padded := J.biUnion fun p => (E p).finsetCells
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]
    let terminal := group.biUnion (fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells)
    let z (k : ℕ) := start + ((k * (M : ℕ) : ℕ) : ℤ)
    let lateral (B : HalfOpenLatticeBox 3) := (projectedLatticeBox (extrudedBox movie time height B) target).finsetCells
    let activeW (k : ℕ) := I.filter fun p => (W p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper axis
    let activeE (k : ℕ) := J.filter fun p => (E p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (E p).upper axis
    let stationary (k : ℕ) := ((activeW k).biUnion fun p => lateral (W p)) ∪ (activeE k).biUnion (fun p => lateral (E p))
    let activeS (k : ℕ) := group.filter fun p => (clip p).normalStart ≤ z k ∧
      z k < (clip p).normalStart + ((clip p).normalLength : ℤ)
    let ports (k : ℕ) := (activeS k).biUnion fun p => (clip p).crossSection
    (∀ p ∈ I, (W p).IsNestedIn (A.axisSlab axis start finish) ∧
      (W p).lower axis ≡ start [ZMOD (M : ℤ)] ∧ (W p).upper axis ≡ start [ZMOD (M : ℤ)]) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
    physical ⊆ wrapper →
    physical ⊆ A.finsetCells →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    Disjoint physical padded →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      max start ((E p).lower axis) ≡ start [ZMOD (M : ℤ)] ∧
      min finish ((E p).upper axis) ≡ start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ axis, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    ((J : Set ρ).PairwiseDisjoint fun p => (E p).finsetCells) →
    Disjoint middle padded →
    ((S : Set κ).PairwiseDisjoint fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) →
    finiteRegionCharge P (S.biUnion fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) = 0 →
    terminal ⊆ extrudedRegion movie time height (A.finsetCells \ (wrapper ∪ padded)) →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ padded) →
    raw ⊆ padded →
    FiniteRegionTiling P (extrudedRegion movie time height (padded \ raw)) →
    (∀ k < n, Nonempty (BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound oldClear
      C mesh frameBound base (reindexRegion e (stationary k)) (reindexRegion e (ports k)))) →
    (∀ stationary ports : Finset (Site 3),
      BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound oldClear C mesh frameBound
        base stationary ports →
      finiteRegionCharge (phaseTargetBlockPalette P movie axis) (base.finsetCells \ (stationary ∪ ports)) = 0 →
      FiniteRegionTiling (phaseTargetBlockPalette P movie axis) (base.finsetCells \ (stationary ∪ ports))) →
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \ terminal) := by
  intro target e ambient base finish middle wrapper padded group terminal z lateral activeW activeE stationary activeS ports
    hMiddle hMidQ hPhysical hPhysicalA hRaw hAvoid hE hPair hMidE hClips hCharge hFit hWrap hSub hShell hData solve
  let all := ((Finset.univ : Finset Bool).disjSum I).disjSum J
  let cat := phaseStationaryCatalogue A axis start finish W E
  have hFinishPhase : finish ≡ start [ZMOD (M : ℤ)] := by
    have hp : ((n * (M : ℕ) : ℕ) : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _))
    simpa only [finish, add_zero] using (Int.ModEq.refl start).add hp
  have hWindow : start ≤ finish := by dsimp only [finish]; omega
  have hMidSub : middle ⊆ (A.axisSlab axis start finish).finsetCells := by
    exact Finset.biUnion_subset.mpr fun p hp => (hMiddle p hp).1.finsetCells_subset
  have hCatAlign := phaseStationaryCatalogue_aligned_lifted A movie axis time height start finish M I W J E
    hStart hFinish hWindow hFinishPhase
    (fun p hp => by
      obtain ⟨h, hl, hu⟩ := hMiddle p hp
      have hBounds := h axis
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hBounds.1 (And.intro hBounds.2.2 (And.intro hl hu)))
    (fun p hp => ⟨(hE p hp).2.1, (hE p hp).2.2.1⟩)
  have hCatUnion := phaseStationaryCatalogue_union A axis start finish I W J E
  have hPos (k : ℕ) (hk : k < n) : z k + (M : ℤ) ≤ finish := by
    have hNat : (k + 1) * (M : ℕ) ≤ n * (M : ℕ) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
    have hInt : (((k + 1) * (M : ℕ) : ℕ) : ℤ) ≤ ((n * (M : ℕ) : ℕ) : ℤ) := Int.ofNat_le.mpr hNat
    rw [Nat.add_mul, Nat.one_mul, Nat.cast_add] at hInt
    dsimp only [z, finish]
    omega
  have hFill := hP.tile_literalWrappedPhase_four M hM all cat A movie axis time height hHeight start n hStart hFinish
    hOrder middle physical J E S clip hMidSub hMidQ hPhysical hRaw hAvoid (fun p hp => (hE p hp).1)
    (fun p hp => (hE p hp).2.2.2) hPair hMidE hCatUnion hCatAlign hClips hCharge hFit hWrap
  have hPhase := hFill (fun k hk hZero => by
    have hz : start ≤ z k := by dsimp only [z]; omega
    have hMask := phaseStationaryCatalogue_active_readback A movie axis time height start finish (z k) (M : ℤ)
      I W J E (Int.ofNat_lt.mpr M.pos) hz (hPos k hk)
    dsimp only [all, cat, finish, z] at hMask hZero ⊢
    rw [hMask] at hZero ⊢
    let residual := ((projectedLatticeBox ambient target).finsetCells \ stationary k) \ ports k
    have hReindex : reindexRegion e residual = base.finsetCells \ (reindexRegion e (stationary k) ∪ reindexRegion e (ports k)) := by
      dsimp only [residual, base]
      rw [reindexRegion_sdiff, reindexRegion_sdiff, ← HalfOpenLatticeBox.reindex_finsetCells]
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hChargeLocal := (finiteRegionCharge_reindex_zero_iff e
      (ContinuousRectangleTilings.deleteAxisPalette P target) residual).mpr hZero
    rw [hReindex] at hChargeLocal
    obtain ⟨G⟩ := hData k hk
    have hLocal := solve (reindexRegion e (stationary k)) (reindexRegion e (ports k)) G hChargeLocal
    rw [← hReindex] at hLocal
    change FiniteRegionTiling
      (ContinuousRectangleTilings.reindexPalette e (ContinuousRectangleTilings.deleteAxisPalette P target))
        (reindexRegion e residual) at hLocal
    have hBack := hLocal.reindex e.symm
    simpa only [reindexPalette_symm_reindex, reindexRegion_symm_reindex] using hBack)
  have hPadded : padded ⊆ A.finsetCells := Finset.biUnion_subset.mpr fun p hp => (hE p hp).1.finsetCells_subset
  have hFitRaw : terminal ⊆ extrudedRegion movie time height (A.finsetCells \ (physical ∪ padded)) := by
    intro u hu
    obtain ⟨hl, hh, hBase⟩ := (mem_extrudedRegion _ _ _ _ u).mp (hFit hu)
    refine (mem_extrudedRegion _ _ _ _ u).mpr ⟨hl, hh, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hBase).1, ?_⟩⟩
    intro hx
    exact (Finset.mem_sdiff.mp hBase).2 ((Finset.mem_union.mp hx).elim
      (fun h => Finset.mem_union_left _ (hPhysical h)) (Finset.mem_union_right _))
  have hActual : FiniteRegionTiling P (extrudedRegion movie time height A.finsetCells \
      ((terminal ∪ extrudedRegion movie time height padded) ∪ extrudedRegion movie time height physical)) := by
    rw [extrudedRegion_box]
    exact hPhase
  exact FiniteRegionTiling.restore_literalPhase_padding_four movie time height A.finsetCells physical raw padded terminal
    hSub hPhysicalA hPadded hFitRaw hAvoid.symm hShell hActual

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.tile_actualGroupedPhase_restore_four_p2mProof_30cf97bc80fa := @ContinuousRectangleTilings.TwoAxisCondition.tile_actualGroupedPhase_restore_four_p2mProof_30cf97bc80fa
