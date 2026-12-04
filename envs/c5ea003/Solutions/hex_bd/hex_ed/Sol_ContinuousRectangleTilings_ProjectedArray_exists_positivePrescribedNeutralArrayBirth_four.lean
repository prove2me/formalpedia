-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.exists_positivePrescribedNeutralArrayBirth_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:09:43.728141+00:00
-- url     : https://prove2.me/submissions/c2f3a35b-bc79-4d25-8522-ba4a2a345453

import Mathlib.Tactic.Abel
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Init
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Definitions.hex_de.hex_42.Def_RectangleTilingsArrayInventory
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_52.hex_f7.Def_RectangleTilingsNetworkPeriodNeutral
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_1b.hex_38.Def_RectangleTilingsPositiveInventory
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Theorems.hex_e2.hex_af.Thm_ContinuousRectangleTilings_exists_uniform_auxiliaryCap_primitiveCover
import Theorems.hex_47.hex_6a.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_auxiliaryPrimitiveUpperRetiling_threshold_four

/-!
# Positive sequences of original array updates

Use the tile-spaced phase row to reverse each individual height update.
A zero polynomial inventory is neutral separately at every positive
height, as seen by consecutive coefficient differences.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}





















private theorem coeff_geometricFactor_X {A : Type*} [CommRing A] (n k : ℕ) :
    (geometricFactor (Polynomial.X : Polynomial A) n).coeff k = if k < n then 1 else 0 := by
  unfold geometricFactor
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem atomCharge_coeff (M : ℕ+) (i : Fin 4) (a : Atom P) (k : ℕ) :
    (atomCharge M i a).coeff k = if k < a.height then footprintCharge M i a else 0 := by
  unfold atomCharge
  rw [Polynomial.coeff_C_mul, coeff_geometricFactor_X]
  by_cases hk : k < a.height <;> simp [hk]

theorem inventoryCharge_coeff (M : ℕ+) (i : Fin 4) (s : Multiset (Atom P)) (k : ℕ) :
    (inventoryCharge M i s).coeff k =
      (s.map (fun a => if k < a.height then footprintCharge M i a else 0)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add, map_add, Polynomial.coeff_add, ih]
    simp only [inventoryCharge, multisetInventoryCharge_singleton, atomCharge_coeff,
      Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton]





end ContinuousRectangleTilings.ProjectedArray

end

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













































theorem auxiliaryBarPalette_zeroCharge_iff (M c d : ℕ+) (hcd : Nat.Coprime c d)
    (U : Finset (Site 3)) :
    finiteRegionCharge (auxiliaryBarPalette M c d) U = 0 ↔
      finiteRegionCharge (ProjectedArray.periodPalette M) U = 0 := by
  simp only [finiteRegionCharge, ← map_sum, Ideal.Quotient.eq_zero_iff_mem,
    auxiliaryBarPalette_chargeIdeal M c d hcd]









open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages







/-- A bounded whole-primitive cover of the actual auxiliary region
compiles to a positive original filling through one literal common band,
leaving one rectangular top export per primitive. -/
theorem TwoAxisCondition.exists_auxiliaryBaseBandRetiling_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ (bound : ℕ) (V : Finset (Site 3))
      (cover : AuxiliaryBasePrimitiveCover M minimum bound V)
      (movie : Fin 4) (start : ℤ) (height : ℕ), minimum ≤ height →
      ∃ Q : Fin cover.count → HalfOpenLatticeBox 4,
        let full := extrudedRegion movie start height V
        let ports := (Finset.univ : Finset (Fin cover.count)).biUnion (fun k => (Q k).finsetCells)
        (∀ k, let support := movie.succAbove (cover.normal k)
          (Q k).lower support = (cover.box k).lower (cover.normal k) ∧
          (Q k).upper support = (cover.box k).upper (cover.normal k) ∧
          (Q k).upper movie = start + (height : ℤ) ∧
          ∀ j ≠ support, 0 < (Q k).upper j - (Q k).lower j ∧
            (Q k).upper j - (Q k).lower j ≤ (minimum : ℤ)) ∧
        Pairwise (fun k l => Disjoint (Q k).finsetCells (Q l).finsetCells) ∧
        ports ⊆ full ∧ FiniteRegionTiling P (full \ ports) ∧
        finiteRegionCharge P ports = finiteRegionCharge P full := by
  obtain ⟨minimum, hMin, hCompile⟩ := hP.exists_auxiliaryPrimitiveUpperRetiling_threshold_four M hM
  refine ⟨minimum, hMin, ?_⟩
  intro bound V cover movie start height hHeight
  have hEach (k : Fin cover.count) :=
    hCompile (cover.box k) (cover.normal k) movie start height (cover.geometry k) hHeight
  choose Q hQ using hEach
  let I : Finset (Fin cover.count) := Finset.univ
  let full (k : Fin cover.count) := extrudedRegion movie start height (cover.box k).finsetCells
  let reserve (k : Fin cover.count) := (Q k).finsetCells
  let box := extrudedRegion movie start height V
  let ports := I.biUnion reserve
  have hCover : I.biUnion full = box := by
    change I.biUnion (fun k => extrudedRegion movie start height (cover.box k).finsetCells) =
      extrudedRegion movie start height V
    rw [← extrudedRegion_biUnion, cover.cover]
  have hDisj : Pairwise (fun k l => Disjoint (full k) (full l)) :=
    fun _ _ he => extrudedRegion_disjoint movie start height (cover.disjoint he)
  have hSub (k : Fin cover.count) : reserve k ⊆ full k := (hQ k).2.2.2.2.1
  have hPorts : Pairwise (fun k l => Disjoint (reserve k) (reserve l)) :=
    fun k l hne => (hDisj hne).mono (hSub k) (hSub l)
  have hIn : ports ⊆ box := by
    rw [← hCover]
    intro u hu
    obtain ⟨k, hk, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨k, hk, hSub k hu⟩
  have hSplit : I.biUnion (fun k => full k \ reserve k) = box \ ports := by
    rw [← hCover]
    ext u
    simp only [ports, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨k, hk, hu, hNot⟩
      refine ⟨⟨k, hk, hu⟩, ?_⟩
      rintro ⟨j, hj, hr⟩
      by_cases he : k = j
      · subst j
        exact hNot hr
      · exact Finset.disjoint_left.mp (hDisj he) hu (hSub j hr)
    · rintro ⟨⟨k, hk, hu⟩, hn⟩
      exact ⟨k, hk, hu, fun h => hn ⟨k, hk, h⟩⟩
  have hTile : FiniteRegionTiling P (box \ ports) := by
    rw [← hSplit]
    apply FiniteRegionTiling.biUnion
    · intro k _ l _ he
      exact (hDisj he).mono Finset.sdiff_subset Finset.sdiff_subset
    · exact fun k _ => (hQ k).2.2.2.2.2.1
  have hCharge := finiteRegionCharge_sdiff_of_subset P box ports hIn
  rw [hTile.charge_eq_zero] at hCharge
  refine ⟨Q, ?_, hPorts, hIn, hTile, (sub_eq_zero.mp hCharge.symm).symm⟩
  intro k
  exact ⟨(hQ k).1, (hQ k).2.1, (hQ k).2.2.1, (hQ k).2.2.2.1⟩

end ContinuousRectangleTilings

end

/-!
# A positive converter at an actual event height

The lower network has a literal two-periodic-side cover.
The upper auxiliary cover retains whole primitives, and the exterior
uses a genuine projected-original tiling. The positive converter
leaves only the stated input, output, and top export regions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings





theorem TwoAxisCondition.exists_positiveLiteralCohortConverter_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ lower upper : ℕ, 0 < lower ∧ 0 < upper ∧
      ∀ (i : Fin 4) (start cut : ℤ) (height bound : ℕ)
        (D F N T : Finset (Site 3)) (_lowerCover : CohortCoreCover M lower N)
        (upperCover : AuxiliaryBasePrimitiveCover M upper bound ((F ∪ N) \ T)),
        start + (lower : ℤ) ≤ cut → cut + (upper : ℤ) ≤ start + (height : ℤ) →
        (M : ℕ) ∣ height → F ∪ N ⊆ D → Disjoint F N → T ⊆ F ∪ N →
        FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P i) (D \ (F ∪ N)) →
        ∃ exports : Fin upperCover.count → HalfOpenLatticeBox 4,
          let top := start + (height : ℤ)
          let ports := Finset.univ.biUnion fun t => (exports t).finsetCells
          (∀ t, let support := i.succAbove (upperCover.normal t)
            (exports t).lower support = (upperCover.box t).lower (upperCover.normal t) ∧
            (exports t).upper support = (upperCover.box t).upper (upperCover.normal t) ∧
            (exports t).upper i = top ∧
            ∀ j ≠ support, 0 < (exports t).upper j - (exports t).lower j ∧
              (exports t).upper j - (exports t).lower j ≤ (upper : ℤ)) ∧
          Pairwise (fun t s => Disjoint (exports t).finsetCells (exports s).finsetCells) ∧
          ports ⊆ literalTailRegion i cut top ((F ∪ N) \ T) ∧
          FiniteRegionTiling P (extrudedRegion i start height D \
            ((literalPrefixRegion i start cut F ∪ literalTailRegion i cut top T) ∪ ports)) ∧
          finiteRegionCharge P ports = finiteRegionCharge P (literalTailRegion i cut top ((F ∪ N) \ T)) := by
  obtain ⟨L, hL, fillLower⟩ := CohortCoreCover.exists_originalPrefix_threshold hP
  obtain ⟨U, hU, fillUpper⟩ := hP.exists_auxiliaryBaseBandRetiling_threshold_four M hM
  refine ⟨L, U, hL, hU, ?_⟩
  intro i start cut height bound D F N T lowerCover upperCover hBefore hAfter hDiv hFit hDisjoint hT hExterior
  dsimp only
  let front := (cut - start).toNat
  let rear := (start + (height : ℤ) - cut).toNat
  have hfront : (front : ℤ) = cut - start :=
    Int.toNat_of_nonneg (by have h := Int.natCast_nonneg L; omega)
  have hrear : (rear : ℤ) = start + (height : ℤ) - cut :=
    Int.toNat_of_nonneg (by have h := Int.natCast_nonneg U; omega)
  have hcut : start + (front : ℤ) = cut := by omega
  have htop : cut + (rear : ℤ) = start + (height : ℤ) := by omega
  have hHeight : front + rear = height := by omega
  have hminF : L ≤ front := by omega
  have hminR : U ≤ rear := by omega
  have hlower : FiniteRegionTiling P (extrudedRegion i start front ((F ∪ N) \ F)) := by
    rw [Finset.union_sdiff_cancel_left hDisjoint]
    exact fillLower M hM N lowerCover i start front hminF
  have houter : FiniteRegionTiling P (extrudedRegion i start (front + rear) (D \ (F ∪ N))) := by
    rw [hHeight]
    exact hExterior.extruded i start height (fun R hR => (hM R hR i).trans hDiv)
  obtain ⟨exports, hPorts, hDisj, hSub, hUpper, hCharge⟩ :=
    fillUpper bound ((F ∪ N) \ T) upperCover i cut rear hminR
  let ports := (Finset.univ : Finset (Fin upperCover.count)).biUnion (fun t => (exports t).finsetCells)
  have ht : FiniteRegionTiling P
      (extrudedRegion i (start + (front : ℤ)) rear ((F ∪ N) \ T) \ ports) := by
    rw [hcut]
    exact hUpper
  have hs : ports ⊆ extrudedRegion i (start + (front : ℤ)) rear ((F ∪ N) \ T) := by
    rw [hcut]
    exact hSub
  have hall := networkPrefix_assemble_with_exports i start front rear D (F ∪ N) F T ports
    hFit Finset.subset_union_left hT hs houter hlower ht
  refine ⟨exports, ?_, hDisj, hSub, ?_, hCharge⟩
  · intro t
    have ht := hPorts t
    dsimp only at ht ⊢
    rw [htop] at ht
    exact ht
  · change FiniteRegionTiling P (extrudedRegion i start height D \
      ((extrudedRegion i start front F ∪ extrudedRegion i cut rear T) ∪ ports))
    rw [hHeight, hcut] at hall
    exact hall

end ContinuousRectangleTilings

end

/-! Positive replacements of physically placed rows at one literal height. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}







theorem footprintCharge_sum_eq_zero_of_neutral_row {n k : ℕ}
    (M : ℕ+) (i : Fin 4) (a : Fin n → Atom P) (hk : 0 < k)
    (hHeight : ∀ j, (a j).height = k) (hZero : inventoryCharge M i (indexedArrayInventory a) = 0) :
    ∑ j, footprintCharge M i (a j) = 0 := by
  have h := congrArg (fun p : Polynomial (Base M) => p.coeff 0) hZero
  change (inventoryCharge M i (indexedArrayInventory a)).coeff 0 = (0 : Polynomial (Base M)).coeff 0 at h
  rw [inventoryCharge_coeff, Polynomial.coeff_zero] at h
  simpa only [indexedArrayInventory, Multiset.map_map, Function.comp_def, hHeight,
    if_pos hk, Finset.sum] using h

theorem arrayRowBase_periodCharge_eq_zero {n k : ℕ} (M : ℕ+) (i : Fin 4)
    (scale : ℕ) (a : Fin n → Atom P) (hk : 0 < k)
    (hScale : Nat.ModEq (M : ℕ) scale 1) (hHeight : ∀ j, (a j).height = k)
    (hZero : inventoryCharge M i (indexedArrayInventory a) = 0)
    (hDisj : Pairwise fun j t => Disjoint (arrayFootprint i (a j) scale).finsetCells
      (arrayFootprint i (a t) scale).finsetCells) :
    finiteRegionCharge (periodPalette M) (arrayRowBase i scale a) = 0 := by
  calc
    _ = ∑ j, finiteRegionCharge (periodPalette M) (arrayFootprint i (a j) scale).finsetCells := by
      unfold arrayRowBase
      conv_lhs => unfold finiteRegionCharge
      rw [Finset.sum_biUnion (fun _ _ _ _ h => hDisj h)]
      rfl
    _ = 0 := by
      simp_rw [arrayFootprint_charge M i _ scale hScale]
      exact footprintCharge_sum_eq_zero_of_neutral_row M i a hk hHeight hZero



theorem row_literalTail_eq {n k : ℕ} (i : Fin 4) (scale height : ℕ) (start : ℤ)
    (a : Fin n → Atom P) (hHeight : ∀ j, (a j).height = k) (hk : k ≤ height) :
    literalTailRegion i (start + (k : ℤ)) (start + (height : ℤ)) (arrayRowBase i scale a) =
      arrayOutputTail Finset.univ i scale start height a := by
  simp only [literalTailRegion, add_sub_add_left_eq_sub, ← Nat.cast_sub hk,
    Int.toNat_natCast, arrayRowBase, extrudedRegion_biUnion, arrayOutputTail, hHeight]















end ContinuousRectangleTilings.ProjectedArray

end

/-! Realize a neutral array birth at prescribed physical anchors. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

/-- The room may use any sufficiently separated array positions.
This permits births in one grouping of the tracks and deaths in another
while the arrays occupy the same physical lanes in between. -/
theorem exists_positivePrescribedNeutralArrayBirth_four_p2mProof_1fbf92ed39ac (hP : TwoAxisCondition P) (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ lower upper minScale : ℕ,
      0 < lower ∧ 0 < upper ∧ 0 < minScale ∧
      ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
      ∀ maxCount : ℕ, ∃ margin room bound : ℕ, 0 < margin ∧
      ∀ {n : ℕ}, n ≤ maxCount → ∀ (placed : Fin n → Atom P) (B : HalfOpenLatticeBox 3)
        (start : ℤ) (k height : ℕ),
        (∀ j, (placed j).height = k) → inventoryCharge M i (indexedArrayInventory placed) = 0 →
        lower ≤ k → k + upper ≤ height → (M : ℕ) ∣ height →
        (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
        (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
        (∀ j t, B.lower t + (margin : ℤ) ≤ (arrayFootprint i (placed j) scale).lower t ∧
          (arrayFootprint i (placed j) scale).upper t + (margin : ℤ) ≤ B.upper t) →
        Pairwise (fun j t => (arrayFootprint i (placed j) scale).SeparatedBy
          (arrayFootprint i (placed t) scale) (margin : ℤ)) →
        ∃ R : GroupedArrayTopExports P M i upper bound (start + (k : ℤ)) (start + (height : ℤ))
            (B.finsetCells \ arrayRowBase i scale placed),
          FiniteRegionTiling P (extrudedRegion i start height B.finsetCells \
            (arrayOutputTail Finset.univ i scale start height placed ∪ R.region)) := by
  classical
  obtain ⟨lower, upper, hLower, hUpper, compile⟩ :=
    hP.exists_positiveLiteralCohortConverter_threshold_four M hM
  obtain ⟨c, d, _, hcd, _, _, hc, hd, _, _, _⟩ := exists_auxiliaryBarScales M upper
  obtain ⟨aMin, hMin, fill⟩ := exists_uniform_auxiliaryCap_primitiveCover M c d hcd upper hc hd
  refine ⟨lower, upper, aMin, hLower, hUpper, hMin, ?_⟩
  intro scale hScaleMin hScale maxCount
  obtain ⟨fat, margin, bound, _, hMargin, fill⟩ := fill 1 maxCount (scale * (M : ℕ))
  refine ⟨margin, max lower fat, bound, hMargin, ?_⟩
  intro n hn placed B start k height hHeight hNeutral hFront hRear hPeriod hRoom hDiv hInside hSep
  let A := arrayRowBase i scale placed
  have hA : A ⊆ B.finsetCells := by
    intro u hu
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
    apply (B.mem_finsetCells_iff u).mpr
    intro t
    have hw := ((arrayFootprint i (placed j) scale).mem_finsetCells_iff u).mp hj t
    have hI := hInside j t
    have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
    omega
  have hCoreLower (j : Fin 3) : (lower : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr (le_max_left lower fat)).trans (hRoom j)
  have hOrdered (j : Fin 3) : B.lower j ≤ B.upper j := by have h := hCoreLower j; omega
  let core : CohortCoreCover M lower B.finsetCells :=
    CohortCoreCover.ofIndexed (fun _ : Unit => B) (fun _ => hCoreLower)
      (fun _ => ⟨0, fun j _ => hDiv j⟩) (fun t s h => (h (Subsingleton.elim t s)).elim) (by simp)
  have hAZero : finiteRegionCharge (periodPalette M) A = 0 :=
    arrayRowBase_periodCharge_eq_zero M i scale placed (hLower.trans_le hFront) hScale hHeight hNeutral
      (fun _ _ hn => (hSep hn).disjoint_finsetCells (Int.natCast_nonneg _))
  have hBZero := (B.exists_periodBarTiling M 0 hOrdered (hDiv 0)).charge_eq_zero
  have hZero : finiteRegionCharge (auxiliaryBarPalette M c d) (B.finsetCells \ A) = 0 := by
    apply (auxiliaryBarPalette_zeroCharge_iff M c d hcd _).mpr
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hA, hBZero, hAZero, sub_zero]
  let cells (_ : Unit) := B
  let holes (_ : Unit) : Finset (Fin n) := Finset.univ
  let hole (_ : Unit) (j : Fin n) := arrayFootprint i (placed j) scale
  have hCells : cohortPuncturedCells cells holes hole = B.finsetCells \ A := by
    simp [cohortPuncturedCells, cells, holes, hole, A, arrayRowBase]
  obtain ⟨cover⟩ := fill cells holes hole (by simp) (fun _ => by simpa [holes] using hn)
    (fun t s h => (h (Subsingleton.elim t s)).elim)
    (fun _ j => (Int.ofNat_le.mpr (le_max_right lower fat)).trans (hRoom j))
    (fun _ j _ t => by
      change (aMin : ℤ) ≤ (arrayFootprint i (placed j) scale).upper t - _ ∧ _
      rw [arrayFootprint_width]
      have ht : 1 ≤ (deleteAxisBox i (placed j).tile.val t : ℕ) := (deleteAxisBox i (placed j).tile.val t).pos
      have hT : (deleteAxisBox i (placed j).tile.val t : ℕ) ≤ (M : ℕ) :=
        Nat.le_of_dvd M.pos (hM (placed j).tile.val (placed j).tile.property (i.succAbove t))
      exact ⟨Int.ofNat_le.mpr (hScaleMin.trans (by simpa only [mul_one] using Nat.mul_le_mul_left scale ht)),
        Int.ofNat_le.mpr (Nat.mul_le_mul_left scale hT)⟩)
    (fun _ j _ t => hInside j t) (fun _ _ _ _ _ hj => hSep hj)
    () (fun t => by cases t; exact Relation.ReflTransGen.refl) (hCells.symm ▸ hZero)
  let U : AuxiliaryBasePrimitiveCover M upper bound ((∅ ∪ B.finsetCells) \ A) :=
    cover.castRegion (hCells.trans (by rw [Finset.empty_union]))
  have hFront' : (lower : ℤ) ≤ k := Int.ofNat_le.mpr hFront
  have hRear' : (k : ℤ) + (upper : ℤ) ≤ height := by exact_mod_cast hRear
  obtain ⟨exports, hSupport, hApart, hContain, hTile, hCharge⟩ :=
    compile i start (start + (k : ℤ)) height bound B.finsetCells ∅ B.finsetCells A core U
      (by omega) (by omega)
      hPeriod (by simp) (by simp) (by simpa using hA)
      (by simpa using FiniteRegionTiling.empty (deleteAxisPalette P i))
  have hOut := row_literalTail_eq i scale height start placed hHeight (by omega)
  have hEmpty : literalPrefixRegion i start (start + (k : ℤ)) ∅ = ∅ := by
    ext u
    simp [literalPrefixRegion, mem_extrudedRegion]
  rw [hEmpty, Finset.empty_union, hOut] at hTile
  have hUpperBase : (∅ ∪ B.finsetCells) \ A = B.finsetCells \ A := by rw [Finset.empty_union]
  let R : GroupedArrayTopExports P M i upper bound (start + (k : ℤ)) (start + (height : ℤ))
      (B.finsetCells \ A) :=
    ⟨U.castRegion hUpperBase, exports, hSupport, hApart, by simpa using hContain, by simpa using hCharge⟩
  exact ⟨R, hTile⟩

end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.exists_positivePrescribedNeutralArrayBirth_four_p2mProof_1fbf92ed39ac := @ContinuousRectangleTilings.ProjectedArray.exists_positivePrescribedNeutralArrayBirth_four_p2mProof_1fbf92ed39ac
