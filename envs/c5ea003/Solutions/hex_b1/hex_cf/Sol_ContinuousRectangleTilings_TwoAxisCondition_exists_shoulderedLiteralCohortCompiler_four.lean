-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_shoulderedLiteralCohortCompiler_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:12:32.875474+00:00
-- url     : https://prove2.me/submissions/1e50af69-ff52-4f7e-9529-8ca9052b9769

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.BigOperators.Associated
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
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_30.hex_27.Def_RectangleTilingsShoulderedUpperPrimitives
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_93.hex_4d.Def_RectangleTilingsFixedWindowExportSelectors
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Theorems.hex_3f.hex_59.Thm_ContinuousRectangleTilings_exists_primitiveBaselineExports_of_fixedRetiler_four

/-!
# Positive pieces of the network prefix converter

The network and room cells use two periodic base sides. The exterior
uses a positive projected tiling through the whole periodic height.
All overlays preserve the literal prefix, tail, and export sets.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- One threshold works for all transport and unrestricted base axes.
The literal prefix height need only exceed the threshold. -/
theorem TwoAxisCondition.exists_networkPrefixPrism_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
      (i : Fin 4) (free : Fin 3) (B : HalfOpenLatticeBox 3) (start : ℤ) (front : ℕ),
      C ≤ front → (C : ℤ) ≤ B.upper free - B.lower free →
      (∀ j, B.lower j ≤ B.upper j) →
      (∀ j ≠ free, (M : ℤ) ∣ B.upper j - B.lower j) →
      FiniteRegionTiling P (extrudedRegion i start front B.finsetCells) := by
  classical
  have hLocal (s : Fin 4 × Fin 3) := hP.exists_twoAxisBandTiling_threshold
    (i := s.1) (j := s.1.succAbove s.2) (Fin.succAbove_ne _ _).symm
  choose cut hFill using hLocal
  let C := (Finset.univ.sup cut) + 1
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro M hM i free B start front hFront hFree hB hPeriodic
  have hc : cut (i, free) ≤ C :=
    (Finset.le_sup (f := cut) (Finset.mem_univ (i, free))).trans (Nat.le_add_right _ _)
  rw [extrudedRegion_box]
  apply hFill (i, free) (extrudedBox i start front B)
  · simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      Int.ofNat_le.mpr (hc.trans hFront)
  · simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using
      (Int.ofNat_le.mpr hc).trans hFree
  · exact extrudedBox_ordered i start front B hB
  · intro R hR k hki hkj
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
    have hj : j ≠ free := fun h => hkj (congrArg i.succAbove h)
    rw [extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    exact (Int.natCast_dvd_natCast.mpr (hM R hR (i.succAbove j))).trans (hPeriodic j hj)

/-- The actual disjoint network and room cells tile positively below
the literal event, even if different cells use different periodic axes. -/
theorem TwoAxisCondition.exists_networkPrefixCells_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (M : ℕ) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
      (i : Fin 4) (cells : Finset ι) (B : ι → HalfOpenLatticeBox 3) (start : ℤ) (front : ℕ),
      C ≤ front → (cells : Set ι).PairwiseDisjoint (fun c => (B c).finsetCells) →
      (∀ c ∈ cells, ∀ j, (C : ℤ) ≤ (B c).upper j - (B c).lower j) →
      (∀ c ∈ cells, ∃ free : Fin 3, ∀ j ≠ free, (M : ℤ) ∣ (B c).upper j - (B c).lower j) →
      FiniteRegionTiling P (extrudedRegion i start front (cells.biUnion fun c => (B c).finsetCells)) := by
  obtain ⟨C, hC, hFill⟩ := hP.exists_networkPrefixPrism_threshold_four
  refine ⟨C, hC, fun M hM i cells B start front hFront hDisj hWide hPeriod => ?_⟩
  rw [extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro c hc d hd hcd
    exact extrudedRegion_disjoint i start front (hDisj hc hd hcd)
  · intro c hc
    obtain ⟨free, hFree⟩ := hPeriod c hc
    exact hFill M hM i free (B c) start front hFront (hWide c hc free)
      (fun j => sub_nonneg.mp ((Int.natCast_nonneg C).trans (hWide c hc j))) hFree





















end ContinuousRectangleTilings

/-! Periodic base pieces of the actual lower part of a cohort converter. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton ProjectedArray



namespace CohortCoreCover

variable {M width : ℕ} {U : Finset (Site 3)}











theorem exists_originalPrefix_threshold {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
      (U : Finset (Site 3)) (_cert : CohortCoreCover M C U) (i : Fin 4) (start : ℤ) (front : ℕ),
      C ≤ front → FiniteRegionTiling P (extrudedRegion i start front U) := by
  obtain ⟨C, hC, fill⟩ := hP.exists_networkPrefixCells_threshold_four
  refine ⟨C, hC, ?_⟩
  intro M hM U cert i start front hf
  rw [← cert.cover]
  exact fill M hM i Finset.univ cert.box start front hf
    (fun _ _ _ _ h => cert.disjoint h) (fun t _ => cert.fat t) (fun t _ => cert.periodic t)

end CohortCoreCover











end ContinuousRectangleTilings

end

/-! Restore selected parts of positively filled long physical wrappers. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem FiniteRegionTiling.biUnion_relative {d : ℕ} {P : Finset (Box d)} {ι : Type*}
    (I : Finset ι) (outer inner : ι → Finset (Site d))
    (hOuter : (I : Set ι).PairwiseDisjoint outer)
    (hSub : ∀ p ∈ I, inner p ⊆ outer p)
    (hTile : ∀ p ∈ I, FiniteRegionTiling P (outer p \ inner p)) :
    FiniteRegionTiling P (I.biUnion outer \ I.biUnion inner) := by
  have hExact : I.biUnion (fun p => outer p \ inner p) = I.biUnion outer \ I.biUnion inner := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨p, hp, hv, hn⟩
      refine ⟨⟨p, hp, hv⟩, ?_⟩
      rintro ⟨q, hq, hu⟩
      by_cases h : p = q
      · subst q
        exact hn hu
      · exact Finset.disjoint_left.mp (hOuter hp hq h) hv (hSub q hq hu)
    · rintro ⟨⟨p, hp, hv⟩, hn⟩
      exact ⟨p, hp, hv, fun h => hn ⟨p, hp, h⟩⟩
  rw [← hExact]
  exact FiniteRegionTiling.biUnion I _ (fun _ hp _ hq hn =>
    (hOuter hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset) hTile

namespace ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}





end ProjectedArray.PositiveArrayStage
end ContinuousRectangleTilings

end

/-! Read exact boundary margins from the full actual fat partition. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings



theorem projectedLatticeBox_cells_subset_of_extruded {D : HalfOpenLatticeBox 4}
    (movie : Fin 4) (start : ℤ) (height : ℕ) (U : Finset (Site 3))
    (hD : D.lower movie < D.upper movie)
    (hSub : D.finsetCells ⊆ extrudedRegion movie start height U) :
    (projectedLatticeBox D movie).finsetCells ⊆ U := by
  intro v hv
  let u : Site 4 := Fin.insertNth movie (D.lower movie) v
  have hu : u ∈ D.finsetCells := by
    apply (D.mem_finsetCells_iff _).mpr
    intro j
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · subst j
      simpa only [u, Fin.insertNth_apply_same] using And.intro (le_refl (D.lower movie)) hD
    · simpa only [u, Fin.insertNth_apply_succAbove] using
        ((projectedLatticeBox D movie).mem_finsetCells_iff v).mp hv k
  simpa only [u, Fin.removeNth_insertNth] using ((mem_extrudedRegion _ _ _ _ _).mp (hSub hu)).2.2



end ContinuousRectangleTilings

end

/-! Emit every native and shoulder primitive on one common literal face. -/
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem TwoAxisCondition.exists_shoulderedLiteralCohortCompiler_four_p2mProof_8c5d51d5867d {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (width : ℕ) (hW : 0 < width) (retile : PrimitiveWindowRetiler P M width)
    (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ (lower : ℕ) (radius : ℤ), 0 < lower ∧ 0 < radius ∧
    let upper := 2 * width + (M : ℕ)
    ∀ {κ : Type} [Fintype κ] (B : HalfOpenLatticeBox 3) (buffer : ℕ) (start : ℤ) (height scale bound : ℕ)
      (space : ℤ) (cut : κ → ℤ) (input core : κ → Finset (Site 3))
      (count : κ → ℕ) (a : ∀ c, Fin (count c) → Atom P),
    let top := start + (height : ℤ)
    let arena (c : κ) := input c ∪ core c
    let arrays (c : κ) := arrayRowBase movie scale (a c)
    let atom (c : κ) (p : Fin (count c)) := arrayFootprint movie (a c p) scale
    (∀ c, start + (lower : ℤ) ≤ cut c ∧ cut c + (upper : ℤ) ≤ top) →
    (Pairwise fun c d => Disjoint (arena c) (arena d)) → (∀ c, Disjoint (input c) (core c)) →
    (∀ c, arrays c ⊆ arena c) → (∀ c j, (a c j).height = (cut c - start).toNat) →
    (∀ c, Pairwise fun j k => Disjoint (atom c j).finsetCells (atom c k).finsetCells) →
    (∀ c, CohortCoreCover M lower (core c)) →
    ∀ C : ∀ c, ShoulderedUpperPrimitives P M movie B (cut c) (top - cut c).toNat buffer bound radius space (arena c) (atom c),
    ∃ X : ∀ c, LiteralCohortStageCertificate P M movie scale (width + M) bound start (cut c) height
      (arena c) (input c) (a c),
      (∀ c p j, j ≠ (X c).streams.normal p →
        (width : ℤ) ≤ ((X c).streams.box p).upper j - ((X c).streams.box p).lower j) ∧
      (∀ c p, EventStreamProtection B movie ((X c).streams.box p) ((X c).streams.normal p) buffer guard) ∧
      (Pairwise fun p q : Σ c, Fin (X c).streams.count =>
        ((X p.1).streams.footprint p.2).SeparatedBy ((X q.1).streams.footprint q.2) guard) ∧
      (∀ c p q, ((X c).streams.footprint p).SeparatedBy (atom c q) space) ∧
      ∃ source : ∀ c, Fin (X c).streams.count → Fin (C c).count,
        ∀ c p,
          let j := (C c).normal (source c p)
          let Q := ((X c).streams.box p)
          (X c).streams.normal p = movie.succAbove j ∧
          Q.lower (movie.succAbove j) = ((C c).box (source c p)).lower j ∧
          Q.upper (movie.succAbove j) = ((C c).box (source c p)).upper j := by
  classical
  obtain ⟨lower, hLow, fillLower⟩ := CohortCoreCover.exists_originalPrefix_threshold hP
  obtain ⟨radius, hRadius, emit⟩ := exists_primitiveBaselineExports_of_fixedRetiler_four M width hW retile guard hGuard
  refine ⟨lower, radius, hLow, hRadius, ?_⟩
  intro upper κ _ B buffer start height scale bound space cut input core count a top arena arrays atom
    hTime hApart hIn hArray hHeight hArrayDisj hCore C
  let front (c : κ) := (cut c - start).toNat
  let rear (c : κ) := (top - cut c).toNat
  have hFits (c : κ) : start ≤ cut c ∧ cut c ≤ top := by
    have h := hTime c
    have hl := Int.natCast_nonneg lower
    have hu := Int.natCast_nonneg upper
    omega
  have hFront (c : κ) : (front c : ℤ) = cut c - start := Int.toNat_of_nonneg (sub_nonneg.mpr (hFits c).1)
  have hRear (c : κ) : (rear c : ℤ) = top - cut c := Int.toNat_of_nonneg (sub_nonneg.mpr (hFits c).2)
  have hStart (c : κ) : start + (front c : ℤ) = cut c := by rw [hFront]; omega
  have hTop (c : κ) : cut c + (rear c : ℤ) = top := by rw [hRear]; omega
  have hSum (c : κ) : front c + rear c = height := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add, hFront, hRear]
    dsimp only [top]
    omega
  have hMinFront (c : κ) : lower ≤ front c := by
    apply Int.ofNat_le.mp
    rw [hFront]
    have h := (hTime c).1
    omega
  have hMinRear (c : κ) : upper ≤ rear c := by
    apply Int.ofNat_le.mp
    rw [hRear]
    have h := (hTime c).2
    omega
  let Key := Σ c, Fin (C c).count
  let primitive (p : Key) := (C p.1).box p.2
  let normal (p : Key) := (C p.1).normal p.2
  let baseline (p : Key) := (C p.1).baseline p.2
  have hPrim (c : κ) (p : Fin (C c).count) : ((C c).box p).finsetCells ⊆ arena c \ arrays c := by
    intro u hu
    rw [show arena c \ arrays c = _ from (C c).cover.symm]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩)
  have hPairPrim : Pairwise fun p q : Key => Disjoint (primitive p).finsetCells (primitive q).finsetCells := by
    rintro ⟨c, p⟩ ⟨d, q⟩ h
    by_cases he : c = d
    · subst d
      exact (C c).disjoint (fun hp => h (congrArg (Sigma.mk c) hp))
    · exact (hApart he).mono ((hPrim c p).trans Finset.sdiff_subset) ((hPrim d q).trans Finset.sdiff_subset)
  have hPrimCells : ((Finset.univ : Finset Key) : Set Key).PairwiseDisjoint (fun p => (primitive p).cells) := by
    intro p _ q _ hn
    exact Set.disjoint_left.mpr fun u hp hq => Finset.disjoint_left.mp (hPairPrim hn)
      (((primitive p).mem_finsetCells_iff u).mpr hp) (((primitive q).mem_finsetCells_iff u).mpr hq)
  obtain ⟨Q, hQ, hPair, hTrans⟩ := emit Finset.univ primitive normal baseline movie
    (fun p => cut p.1) (fun p => rear p.1) hPrimCells (fun p _ => (C p.1).baselines p.2)
    (fun p _ => (C p.1).normal_pos p.2) (fun p _ => (C p.1).periodic p.2) (fun p _ => hMinRear p.1)
  let box (c : κ) (p : Fin (C c).count) := Q ⟨c, p⟩
  let region (c : κ) := Finset.univ.biUnion fun p => (box c p).finsetCells
  let room (c : κ) (p : Fin (C c).count) := extrudedRegion movie (cut c) (rear c) ((C c).box p).finsetCells
  have hAt (c : κ) (p : Fin (C c).count) := hQ ⟨c, p⟩ (Finset.mem_univ _)
  have hRoomSub (c : κ) (p : Fin (C c).count) : (box c p).finsetCells ⊆ room c p := (hAt c p).2.2.2.2.1
  have hRoomPair (c : κ) : Pairwise fun p q => Disjoint (room c p) (room c q) :=
    fun _ _ h => extrudedRegion_disjoint _ _ _ ((C c).disjoint h)
  have hFillLocal (c : κ) (p : Fin (C c).count) : FiniteRegionTiling P (room c p \ (box c p).finsetCells) :=
    (hAt c p).2.2.2.2.2.1
  have hReadPort (c : κ) : region c ⊆ extrudedRegion movie (cut c) (rear c) (arena c \ arrays c) := by
    apply Finset.biUnion_subset.mpr
    intro p _ u hu
    obtain ⟨hL, hU, hProj⟩ := (mem_extrudedRegion _ _ _ _ _).mp (hRoomSub c p hu)
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hL, hU, hPrim c p hProj⟩
  have hRearPositive (c : κ) : FiniteRegionTiling P
      (extrudedRegion movie (cut c) (rear c) (arena c \ arrays c) \ region c) := by
    let full := Finset.univ.biUnion (room c)
    let direct := extrudedRegion movie (cut c) (rear c) (C c).direct
    have hDirect : Disjoint full direct := by
      change Disjoint (Finset.univ.biUnion (room c)) _
      rw [show (Finset.univ.biUnion (room c)) = extrudedRegion movie (cut c) (rear c)
        (Finset.univ.biUnion fun p => ((C c).box p).finsetCells) from (extrudedRegion_biUnion _ _ _ _ _).symm]
      exact extrudedRegion_disjoint _ _ _ (C c).directDisjoint
    have hTotal : full ∪ direct = extrudedRegion movie (cut c) (rear c) (arena c \ arrays c) := by
      dsimp only [full, direct, room]
      rw [← extrudedRegion_biUnion, show arena c \ arrays c = _ from (C c).cover.symm]
      ext u
      simp only [Finset.mem_union, mem_extrudedRegion]
      tauto
    have hSub : region c ⊆ full := Finset.biUnion_mono (fun p _ => hRoomSub c p)
    have h := FiniteRegionTiling.biUnion_relative (Finset.univ : Finset (Fin (C c).count)) (room c)
      (fun p => (box c p).finsetCells) (fun _ _ _ _ hn => hRoomPair c hn)
      (fun p _ => hRoomSub c p) (fun p _ => hFillLocal c p)
    change FiniteRegionTiling P (full \ region c) at h
    have hFix : direct \ region c = direct := by
      ext u
      exact ⟨fun hz => (Finset.mem_sdiff.mp hz).1,
        fun hz => Finset.mem_sdiff.mpr ⟨hz, fun hp => Finset.disjoint_left.mp hDirect (hSub hp) hz⟩⟩
    rw [← hTotal, Finset.union_sdiff_distrib, hFix]
    exact h.union (C c).positive (hDirect.mono_left Finset.sdiff_subset)
  let S (c : κ) : LiteralMoviePorts M movie top (width + M) bound true (region c) :=
    { count := (C c).count
      count_le := (C c).count_le
      box := box c
      normal := fun p => movie.succAbove ((C c).normal p)
      normal_ne := fun p => Fin.succAbove_ne movie ((C c).normal p)
      normal_pos := fun p => by
        rw [(hAt c p).1, (hAt c p).2.1]
        exact (C c).normal_pos p
      periodic := fun p => by
        rw [(hAt c p).1, (hAt c p).2.1]
        exact (C c).periodic p
      transverse := fun p j hj => by
        obtain ⟨hl, hu⟩ := (hAt c p).2.2.2.1 j hj
        exact ⟨(Int.natCast_pos.mpr hW).trans_le hl, by push_cast; exact hu.le⟩
      on_face := fun p => (hAt c p).2.2.1.trans (hTop c)
      disjoint := fun _ _ h => (hRoomPair c h).mono (hRoomSub c _) (hRoomSub c _)
      cover := rfl }
  let X (c : κ) : LiteralCohortStageCertificate P M movie scale (width + M) bound start (cut c) height
      (arena c) (input c) (a c) := by
    have hl : FiniteRegionTiling P (extrudedRegion movie start (front c) (arena c \ input c)) := by
      change FiniteRegionTiling P (extrudedRegion movie start (front c) ((input c ∪ core c) \ input c))
      rw [Finset.union_sdiff_cancel_left (hIn c)]
      exact fillLower M hM (core c) (hCore c) movie start (front c) (hMinFront c)
    have he : FiniteRegionTiling P (extrudedRegion movie start (front c + rear c) (arena c \ arena c)) := by
      rw [show extrudedRegion movie start (front c + rear c) (arena c \ arena c) = ∅ from by
        ext u; simp [mem_extrudedRegion]]
      exact FiniteRegionTiling.empty P
    have hb := networkPrefix_assemble_with_exports movie start (front c) (rear c) (arena c) (arena c)
      (input c) (arrays c) (region c) Finset.Subset.rfl Finset.subset_union_left (hArray c)
      (by rw [hStart]; exact hReadPort c) he hl (by rw [hStart]; exact hRearPositive c)
    rw [hSum, hStart] at hb
    exact ⟨hFits c, Finset.subset_union_left, hArray c, hHeight c, hArrayDisj c, region c, S c, hReadPort c, hb⟩
  refine ⟨X, fun c p j h => ((hAt c p).2.2.2.1 j h).1, ?_, ?_, ?_, fun _ p => p, ?_⟩
  · intro c p
    have h := (C c).wall p
    have hEnds := And.intro (hAt c p).1 (hAt c p).2.1
    have hT := hTrans (⟨c, p⟩ : Key) (Finset.mem_univ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      have he : j = (C c).normal p := Fin.succAbove_right_injective hj
      subst j
      change (((box c p).lower _ = B.lower _ ∨ _) ∧ ((box c p).upper _ = B.upper _ ∨ _))
      rw [hEnds.1, hEnds.2]
      exact h.1
    · intro j hj
      have he : j = (C c).normal p := Fin.succAbove_right_injective hj
      subst j
      change _ ≤ (box c p).lower _ - _ ∨ _ ≤ _ - (box c p).upper _
      rw [hEnds.1, hEnds.2]
      exact h.2.1
    · intro j hj
      have hh := hT j (fun he => hj (congrArg movie.succAbove he))
      have hn := (C c).ambient p j
      change (B.lower j ≤ ((C c).box p).lower j) ∧ _ ∧ (((C c).box p).upper j ≤ B.upper j) at hn
      change guard ≤ (box c p).lower (movie.succAbove j) - B.lower j ∧
        guard ≤ B.upper j - (box c p).upper (movie.succAbove j)
      change ((C c).box p).lower j + guard ≤ (box c p).lower (movie.succAbove j) ∧
        (box c p).upper (movie.succAbove j) + guard ≤ ((C c).box p).upper j at hh
      exact ⟨by omega, by omega⟩
    · intro j hj
      have he : j = (C c).normal p := Fin.succAbove_right_injective hj
      subst j
      unfold HalfOpenLatticeBox.NormalContactWidth
      change ((box c p).lower _ = B.lower _ ∨ (box c p).upper _ = B.upper _) → _ ≤ (box c p).upper _ - (box c p).lower _
      rw [hEnds.1, hEnds.2]
      exact h.2.2
  · intro p q h
    exact hPair (x := (⟨p.1, p.2⟩ : Key)) (y := ⟨q.1, q.2⟩) (Finset.mem_univ _) (Finset.mem_univ _) h
  · intro c p q
    let R := projectedLatticeBox (box c p) movie
    have ht := ((hAt c p).2.2.2.1 movie (Fin.succAbove_ne _ _).symm).1
    have hTimePos : (box c p).lower movie < (box c p).upper movie :=
      sub_pos.mp ((Int.natCast_pos.mpr hW).trans_le ht)
    have hPos (j : Fin 3) : R.lower j < R.upper j := by
      by_cases h : j = (C c).normal p
      · subst j
        change (box c p).lower _ < (box c p).upper _
        rw [(hAt c p).1, (hAt c p).2.1]
        exact (C c).normal_pos p
      · exact sub_pos.mp ((Int.natCast_pos.mpr hW).trans_le
          (((hAt c p).2.2.2.1 (movie.succAbove j)
            (fun he => h (Fin.succAbove_right_injective he))).1))
    have hSub := projectedLatticeBox_cells_subset_of_extruded movie (cut c) (rear c)
      ((C c).box p).finsetCells hTimePos (hRoomSub c p)
    exact (C c).clear p q R (HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset hPos hSub) hPos
      (hAt c p).2.2.2.2.2.2.2
  · intro c p
    exact ⟨rfl, (hAt c p).1, (hAt c p).2.1⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_shoulderedLiteralCohortCompiler_four_p2mProof_8c5d51d5867d := @ContinuousRectangleTilings.TwoAxisCondition.exists_shoulderedLiteralCohortCompiler_four_p2mProof_8c5d51d5867d
