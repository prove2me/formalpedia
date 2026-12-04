-- Prove2me | solution 1 for ContinuousRectangleTilings.EarlyWallReserve.heterogeneous_shortens_exactly
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:10:47.887415+00:00
-- url     : https://prove2.me/submissions/a1c2bb2e-20e6-42dd-8238-bd5e98efbd68

import Mathlib.Data.Finset.Max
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_fa.hex_b9.Def_RectangleTilingsCutAtlasReadback
import Definitions.hex_70.hex_f5.Def_RectangleTilingsEarlyWallReserveCompression
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_b2.hex_ea.Def_RectangleTilingsWallReserveCharts
import Definitions.hex_d5.hex_5e.Def_RectangleTilingsAuxiliaryCutAtlasCover
import Definitions.hex_17.hex_5d.Def_RectangleTilingsCompressedCutFamilies
import Definitions.hex_e1.hex_62.Def_RectangleTilingsCompressedNativeInput
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart

/-! Exact region and receiving-plane readback in one auxiliary atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings





theorem stretchRegion_union (φ : Fin 3 → ℤ → ℤ) (U V : Finset (Site 3)) :
    stretchRegion φ (U ∪ V) = stretchRegion φ U ∪ stretchRegion φ V := by
  ext x
  change x ∈ (U ∪ V).biUnion _ ↔ x ∈ U.biUnion _ ∪ V.biUnion _
  simp only [Finset.mem_biUnion, Finset.mem_union]
  exact ⟨fun ⟨y, h, hp⟩ => h.elim (fun hu => Or.inl ⟨y, hu, hp⟩) (fun hv => Or.inr ⟨y, hv, hp⟩),
    fun h => h.elim (fun ⟨y, hu, hp⟩ => ⟨y, Or.inl hu, hp⟩) (fun ⟨y, hv, hp⟩ => ⟨y, Or.inr hv, hp⟩)⟩



end ContinuousRectangleTilings

end

/-! Reserve fixed period-wide wall strips before compressing the later interior chart. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

namespace EarlyWallReserve









theorem restore_phase {lo hi reserve period : ℤ} (h : period ∣ reserve) (x : ℤ) :
    restore lo hi reserve x ≡ x [ZMOD period] := by
  have hR := Int.modEq_zero_iff_dvd.mpr h
  have hTwo := hR.add hR
  unfold restore
  split_ifs
  · rfl
  · simpa only [zero_add, add_zero, mul_zero, ← two_mul] using (Int.ModEq.refl x).add hTwo
  · simpa only [add_zero] using (Int.ModEq.refl x).add hR









end EarlyWallReserve

end ContinuousRectangleTilings

end

/-! Restore the physical positive H-cover from its actual reduced cap chart. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.EarlyWallReserve

theorem finiteRegionCharge_shortenBox_eq {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (period : ℕ+) (hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    {A B : HalfOpenLatticeBox 3} {reserve : ℤ}
    (hReserve : 0 ≤ reserve) (hDvd : (period : ℤ) ∣ reserve)
    (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : EligibleBox A B reserve) (hOrd : ∀ j, B.lower j ≤ B.upper j) :
    finiteRegionCharge Q (shortenBox A reserve B).finsetCells = finiteRegionCharge Q B.finsetCells := by
  let D := shortenBox A reserve B
  have hShort (j : Fin 3) : D.lower j ≤ D.upper j :=
    (shorten_le_iff hReserve (hRoom j) (hB j).1 (hB j).2).mpr (hOrd j)
  have hPhysLower (j : Fin 3) : B.lower j ≡ D.lower j [ZMOD (period : ℤ)] := by
    have h := restore_phase (lo := A.lower j) (hi := A.upper j) hDvd (D.lower j)
    rw [show restore (A.lower j) (A.upper j) reserve (D.lower j) = B.lower j from
      recover_of_eligible (hRoom j) hReserve (hB j).1] at h
    exact h
  have hPhysUpper (j : Fin 3) : B.upper j ≡ D.upper j [ZMOD (period : ℤ)] := by
    have h := restore_phase (lo := A.lower j) (hi := A.upper j) hDvd (D.upper j)
    rw [show restore (A.lower j) (A.upper j) reserve (D.upper j) = B.upper j from
      recover_of_eligible (hRoom j) hReserve (hB j).2] at h
    exact h
  have hSide (j : Fin 3) : Nat.ModEq (period : ℕ) (latticeBoxSideLengths D j) (latticeBoxSideLengths B j) := by
    apply Int.natCast_modEq_iff.mp
    have h₁ : ((latticeBoxSideLengths D j : ℕ) : ℤ) = D.upper j - D.lower j :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hShort j))
    have h₂ : ((latticeBoxSideLengths B j : ℕ) : ℤ) = B.upper j - B.lower j :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hOrd j))
    rw [h₁, h₂]
    exact ((hPhysUpper j).sub (hPhysLower j)).symm
  have h := hQ.finiteRegionCharge_eq_of_box_modEq_three period hPeriod D.lower B.lower
    (latticeBoxSideLengths D) (latticeBoxSideLengths B) (fun j => (hPhysLower j).symm) hSide
  rw [runGeometryBox_sideLengths_eq D hShort, runGeometryBox_sideLengths_eq B hOrd] at h
  exact h

theorem stretch_shortenBoxes {ι : Type*} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    {A : HalfOpenLatticeBox 3} {reserve : ℤ}
    (hReserve : 0 ≤ reserve) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : ∀ t ∈ I, EligibleBox A (B t) reserve) :
    stretchRegion (fun j => restore (A.lower j) (A.upper j) reserve)
      (I.biUnion fun t => (shortenBox A reserve (B t)).finsetCells) = I.biUnion (fun t => (B t).finsetCells) := by
  rw [stretchRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro t ht
  rw [stretchRegion_box _ (fun _ => restore_strictMono hReserve), restore_shortenBox hReserve hRoom (hB t ht)]

theorem finiteRegionCharge_shortenBoxes_eq {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (period : ℕ+) (hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    {ι : Type*} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    {A : HalfOpenLatticeBox 3} {reserve : ℤ}
    (hReserve : 0 ≤ reserve) (hDvd : (period : ℤ) ∣ reserve)
    (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : ∀ t ∈ I, EligibleBox A (B t) reserve) (hOrd : ∀ t ∈ I, ∀ j, (B t).lower j ≤ (B t).upper j)
    (hPair : (I : Set ι).PairwiseDisjoint fun t => (B t).finsetCells) :
    finiteRegionCharge Q (I.biUnion fun t => (shortenBox A reserve (B t)).finsetCells) =
      finiteRegionCharge Q (I.biUnion fun t => (B t).finsetCells) := by
  have hp : (I : Set ι).PairwiseDisjoint fun t => (shortenBox A reserve (B t)).finsetCells := by
    intro i hi j hj hne
    let φ k := restore (A.lower k) (A.upper k) reserve
    have hm (k : Fin 3) : StrictMono (φ k) := restore_strictMono hReserve
    apply (stretchRegion_disjoint_iff φ hm _ _).mp
    rw [stretchRegion_box φ hm, stretchRegion_box φ hm, restore_shortenBox hReserve hRoom (hB i hi),
      restore_shortenBox hReserve hRoom (hB j hj)]
    exact hPair hi hj hne
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion hp, Finset.sum_biUnion hPair]
  exact Finset.sum_congr rfl fun t ht => finiteRegionCharge_shortenBox_eq hQ period hPeriod
    hReserve hDvd hRoom (hB t ht) (hOrd t ht)



end ContinuousRectangleTilings.EarlyWallReserve

end

/-! The ordinary event's full upper residual is a literal charge-preserving shortening. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.EarlyWallReserve

theorem heterogeneous_shortens_exactly_p2mProof_eb189526c30d {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (period : ℕ+) (hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    (A : HalfOpenLatticeBox 3) (reserve : ℤ) (hReserve : 0 ≤ reserve) (hDvd : (period : ℤ) ∣ reserve)
    (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    {κ τ : Type} [Fintype κ] [Fintype τ]
    {regFat natFat : ℤ} {region : Finset (Site 3)} (G : ExteriorFatChart regFat region)
    (input path : κ → Finset (Site 3)) (C : ∀ i, ExteriorFatChart natFat (path i))
    (first : ∀ i, Fin (C i).count)
    (F : ∀ i, CohortInputBoxChart natFat (input i) ((C i).cell (first i)))
    (oldCount : τ → ℕ) (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3)
    (hReg : 0 ≤ regFat) (hNat : 0 ≤ natFat)
    (hGCut : ∀ p, EligibleBox A (G.cell p) reserve)
    (hCCut : ∀ i p, EligibleBox A ((C i).cell p) reserve)
    (hFCut : ∀ i p, EligibleBox A ((F i).box p) reserve)
    (hOldCut : ∀ t p, EligibleBox A (old t p) reserve)
    (hOldOrd : ∀ t p j, (old t p).lower j ≤ (old t p).upper j)
    (hOldPair : Pairwise fun p q : Σ t, Fin (oldCount t) => Disjoint (old p.1 p.2).finsetCells (old q.1 q.2).finsetCells)
    (hOldSub : ∀ t p, (old t p).finsetCells ⊆ region)
    (hDis : ∀ i, Disjoint (input i) (path i))
    (hPair : Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j))
    (hOutside : ∀ i, Disjoint region (input i ∪ path i)) :
    let base := Finset.univ.biUnion fun v => (shortenBox A reserve (G.cell v)).finsetCells
    let inp (i : κ) := Finset.univ.biUnion fun v => (shortenBox A reserve ((F i).box v)).finsetCells
    let run (i : κ) := Finset.univ.biUnion fun v => (shortenBox A reserve ((C i).cell v)).finsetCells
    let arrays := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells
    let holes := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (shortenBox A reserve (old t p)).finsetCells
    let large := (region \ arrays) ∪ Finset.univ.biUnion fun i => input i ∪ path i
    let small := (base \ holes) ∪ Finset.univ.biUnion fun i => inp i ∪ run i
    stretchRegion (fun j => restore (A.lower j) (A.upper j) reserve) small = large ∧
      finiteRegionCharge Q small = finiteRegionCharge Q large := by
  classical
  intro base inp run arrays holes large small
  let New (D B : Finset (Site 3)) := stretchRegion (fun j => restore (A.lower j) (A.upper j) reserve) D = B ∧
    finiteRegionCharge Q D = finiteRegionCharge Q B
  let φ (j : Fin 3) := restore (A.lower j) (A.upper j) reserve
  have hm (j : Fin 3) : StrictMono (φ j) := restore_strictMono hReserve
  have hData {ι : Type} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
      (hCut : ∀ a ∈ I, EligibleBox A (B a) reserve)
      (hOrd : ∀ a ∈ I, ∀ j, (B a).lower j ≤ (B a).upper j)
      (hApart : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells) :
      New (I.biUnion fun p => (shortenBox A reserve (B p)).finsetCells) (I.biUnion fun p => (B p).finsetCells) :=
    ⟨stretch_shortenBoxes I B hReserve hRoom hCut,
      finiteRegionCharge_shortenBoxes_eq hQ period hPeriod I B hReserve hDvd hRoom hCut hOrd hApart⟩
  have hChart {fat : ℤ} {U : Finset (Site 3)} (G : ExteriorFatChart fat U) (hf : 0 ≤ fat)
      (hCut : ∀ p, EligibleBox A (G.cell p) reserve) :
      New (Finset.univ.biUnion fun p => (shortenBox A reserve (G.cell p)).finsetCells) U := by
    have hOrd (p : Fin G.count) (j : Fin 3) : (G.cell p).lower j ≤ (G.cell p).upper j := by
      have h := G.width p j
      omega
    have hPair : ((Finset.univ : Finset (Fin G.count)) : Set (Fin G.count)).PairwiseDisjoint (fun p => (G.cell p).finsetCells) := by
      intro p _ q _ hn
      exact Finset.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (G.disjoint hn)
        (((G.cell p).mem_finsetCells_iff x).mp hx) (((G.cell q).mem_finsetCells_iff x).mp hy)
    have h := hData Finset.univ G.cell (fun p _ => hCut p) (fun p _ j => hOrd p j)
      (fun p hp q hq hn => hPair hp hq hn)
    exact ⟨h.1.trans G.cover, h.2.trans (congrArg (finiteRegionCharge Q) G.cover)⟩
  have hb : New base region := hChart G hReg hGCut
  have hi (z : κ) : New (inp z) (input z) := hChart (F z).asExteriorChart hNat (hFCut z)
  have hc (z : κ) : New (run z) (path z) := hChart (C z) hNat (hCCut z)
  have hh : New holes arrays := by
    let I : Finset (Σ t, Fin (oldCount t)) := Finset.univ
    let B (p : Σ t, Fin (oldCount t)) := old p.1 p.2
    have hRead (f : HalfOpenLatticeBox 3 → Finset (Site 3)) :
        I.biUnion (fun t => f (B t)) = Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => f (old t p) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, I]
      exact ⟨fun ⟨⟨t, p⟩, h⟩ => ⟨t, p, h⟩, fun ⟨t, p, h⟩ => ⟨⟨t, p⟩, h⟩⟩
    change New (Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (shortenBox A reserve (old t p)).finsetCells)
      (Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells)
    rw [← hRead (fun B => (shortenBox A reserve B).finsetCells), ← hRead HalfOpenLatticeBox.finsetCells]
    exact hData I B (fun t _ => hOldCut t.1 t.2) (fun t _ => hOldOrd t.1 t.2) (fun _ _ _ _ hn => hOldPair hn)
  have hs : arrays ⊆ region := Finset.biUnion_subset.mpr fun t _ => Finset.biUnion_subset.mpr fun p _ => hOldSub t p
  have hNewSub : holes ⊆ base := by
    apply (stretchRegion_subset_iff φ hm _ _).mp
    change stretchRegion φ holes ⊆ stretchRegion φ base
    rw [hh.1, hb.1]
    exact hs
  have hS : New (base \ holes) (region \ arrays) := by
    constructor
    · change stretchRegion φ (base \ holes) = _
      rw [stretchRegion_sdiff φ hm, hb.1, hh.1]
    · rw [finiteRegionCharge_sdiff_of_subset _ _ _ hNewSub, finiteRegionCharge_sdiff_of_subset _ _ _ hs, hb.2, hh.2]
  have hUnion {D E X Y : Finset (Site 3)} (hd : New D X) (he : New E Y) (hOld : Disjoint X Y) :
      New (D ∪ E) (X ∪ Y) := by
    have hNew : Disjoint D E := by
      apply (stretchRegion_disjoint_iff φ hm _ _).mp
      change Disjoint (stretchRegion φ D) (stretchRegion φ E)
      rw [hd.1, he.1]
      exact hOld
    constructor
    · change stretchRegion φ (D ∪ E) = _
      rw [stretchRegion_union, hd.1, he.1]
    · rw [finiteRegionCharge_union _ _ _ hNew, finiteRegionCharge_union _ _ _ hOld, hd.2, he.2]
  have hB (i : κ) : New (inp i ∪ run i) (input i ∪ path i) := hUnion (hi i) (hc i) (hDis i)
  have hAll : New (Finset.univ.biUnion fun i => inp i ∪ run i) (Finset.univ.biUnion fun i => input i ∪ path i) := by
    have hp : Pairwise fun p q => Disjoint (inp p ∪ run p) (inp q ∪ run q) := by
      intro p q hn
      apply (stretchRegion_disjoint_iff φ hm _ _).mp
      change Disjoint (stretchRegion φ (inp p ∪ run p)) (stretchRegion φ (inp q ∪ run q))
      rw [(hB p).1, (hB q).1]
      exact hPair hn
    constructor
    · change stretchRegion φ (Finset.univ.biUnion _) = _
      rw [stretchRegion_biUnion]
      exact Finset.biUnion_congr rfl (fun i _ => (hB i).1)
    · unfold finiteRegionCharge
      rw [Finset.sum_biUnion (fun _ _ _ _ hn => hp hn), Finset.sum_biUnion (fun _ _ _ _ hn => hPair hn)]
      exact Finset.sum_congr rfl (fun i _ => (hB i).2)
  apply hUnion hS hAll
  exact Finset.disjoint_left.mpr fun x hx hy => by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (hOutside i) (Finset.mem_sdiff.mp hx).1 hi

end ContinuousRectangleTilings.EarlyWallReserve

end

theorem solution : type_of% @ContinuousRectangleTilings.EarlyWallReserve.heterogeneous_shortens_exactly_p2mProof_eb189526c30d := @ContinuousRectangleTilings.EarlyWallReserve.heterogeneous_shortens_exactly_p2mProof_eb189526c30d
