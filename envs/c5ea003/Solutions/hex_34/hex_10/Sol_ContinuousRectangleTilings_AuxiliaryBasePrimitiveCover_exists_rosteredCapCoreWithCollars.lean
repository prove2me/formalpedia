-- Prove2me | solution 1 for ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.exists_rosteredCapCoreWithCollars
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:00:54.545601+00:00
-- url     : https://prove2.me/submissions/85de528f-6f22-4536-81d4-ef7adfacca16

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
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_12.hex_1f.Def_RectangleTilingsRosteredPositiveCapCore
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Theorems.hex_b7.hex_e6.Thm_ContinuousRectangleTilings_AuxiliaryBasePrimitiveCover_exists_rosteredOutletWindows

/-!
# Positive pieces of the network prefix converter

The network and room cells use two periodic base sides. The exterior
uses a positive projected tiling through the whole periodic height.
All overlays preserve the literal prefix, tail, and export sets.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings



















theorem networkPrefix_disjointExportUnion {P : Finset (Box 4)} {ι : Type*}
    (I : Finset ι) (full reserve : ι → Finset (Site 4))
    (hDisj : (I : Set ι).PairwiseDisjoint full)
    (hSub : ∀ j ∈ I, reserve j ⊆ full j)
    (hTile : ∀ j ∈ I, FiniteRegionTiling P (full j \ reserve j)) :
    let total := I.biUnion full
    let ports := I.biUnion reserve
    ports ⊆ total ∧ (I : Set ι).PairwiseDisjoint reserve ∧
      FiniteRegionTiling P (total \ ports) ∧ finiteRegionCharge P ports = finiteRegionCharge P total := by
  let total := I.biUnion full
  let ports := I.biUnion reserve
  have hAllSub : ports ⊆ total := by
    intro u hu
    obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨t, ht, hSub t ht hu⟩
  have hAllDisj : (I : Set ι).PairwiseDisjoint reserve :=
    fun t ht s hs hts => (hDisj ht hs hts).mono (hSub t ht) (hSub s hs)
  have hEq : I.biUnion (fun t => full t \ reserve t) = total \ ports := by
    ext u
    simp only [total, ports, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨t, ht, hU, hNot⟩
      refine ⟨⟨t, ht, hU⟩, ?_⟩
      rintro ⟨s, hs, hUs⟩
      by_cases he : t = s
      · subst s
        exact hNot hUs
      · exact Finset.disjoint_left.mp (hDisj ht hs he) hU (hSub s hs hUs)
    · rintro ⟨⟨t, ht, hU⟩, hN⟩
      exact ⟨t, ht, hU, fun h => hN ⟨t, ht, h⟩⟩
  have hFill : FiniteRegionTiling P (total \ ports) := by
    rw [← hEq]
    apply FiniteRegionTiling.biUnion
    · intro t ht s hs hts
      exact (hDisj ht hs hts).mono Finset.sdiff_subset Finset.sdiff_subset
    · exact hTile
  have hq := finiteRegionCharge_sdiff_of_subset P total ports hAllSub
  rw [hFill.charge_eq_zero] at hq
  exact ⟨hAllSub, hAllDisj, hFill, (sub_eq_zero.mp hq.symm).symm⟩





end ContinuousRectangleTilings

/-! Read a finite protected outlet family as a literal movie-port catalogue. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

theorem exists_literalMoviePorts_of_indexed {κ : Type*} [Fintype κ]
    (M : ℕ+) (movie : Fin 4) (face : ℤ) (upper bound : ℕ) (forward : Bool)
    (D : κ → HalfOpenLatticeBox 4) (normal : κ → Fin 4)
    (hCount : Fintype.card κ ≤ bound)
    (hNe : ∀ p, normal p ≠ movie)
    (hPos : ∀ p, (D p).lower (normal p) < (D p).upper (normal p))
    (hPeriod : ∀ p, (M : ℤ) ∣ (D p).upper (normal p) - (D p).lower (normal p))
    (hWidth : ∀ p j, j ≠ normal p → 0 < (D p).upper j - (D p).lower j ∧
      (D p).upper j - (D p).lower j ≤ (upper : ℤ))
    (hFace : ∀ p, (if forward then (D p).upper movie else (D p).lower movie) = face)
    (hApart : Pairwise fun p q => Disjoint (D p).finsetCells (D q).finsetCells) :
    let U := (Finset.univ : Finset κ).biUnion (fun p => (D p).finsetCells)
    ∃ S : LiteralMoviePorts M movie face upper bound forward U,
      ∃ e : Fin S.count ≃ κ, ∀ p, S.box p = D (e p) ∧ S.normal p = normal (e p) := by
  intro U
  let n := Fintype.card κ
  let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let S : LiteralMoviePorts M movie face upper bound forward U := {
    count := n
    count_le := hCount
    box := D ∘ e
    normal := normal ∘ e
    normal_ne := fun p => hNe (e p)
    normal_pos := fun p => hPos (e p)
    periodic := fun p => hPeriod (e p)
    transverse := fun p j => hWidth (e p) j
    on_face := fun p => hFace (e p)
    disjoint := fun _ _ h => hApart (fun he => h (e.injective he))
    cover := by
      ext u
      simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨p, h⟩ => ⟨e p, h⟩, fun ⟨p, h⟩ => ⟨e.symm p, by simpa using h⟩⟩ }
  exact ⟨S, e, fun _ => ⟨rfl, rfl⟩⟩

end ContinuousRectangleTilings.ProjectedArray

end

/-! Read back a protected indexed family without changing any outlet. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

theorem exists_literalTopPorts_of_protectedBoxes {κ : Type*} [Fintype κ]
    (M : ℕ+) (movie : Fin 4) (face : ℤ) (C bound : ℕ) (hC : 0 < C)
    (D : κ → HalfOpenLatticeBox 4) (normal : κ → Fin 4) (guard : ℤ) (hGuard : 0 ≤ guard)
    (hCount : Fintype.card κ ≤ bound)
    (hNe : ∀ p, normal p ≠ movie)
    (hPos : ∀ p, (D p).lower (normal p) < (D p).upper (normal p))
    (hPeriod : ∀ p, (M : ℤ) ∣ (D p).upper (normal p) - (D p).lower (normal p))
    (hWidth : ∀ p j, j ≠ normal p → (C : ℤ) ≤ (D p).upper j - (D p).lower j ∧
      (D p).upper j - (D p).lower j < (C : ℤ) + (M : ℤ))
    (hFace : ∀ p, (D p).upper movie = face)
    (hSep : Pairwise fun p q => (projectedLatticeBox (D p) movie).SeparatedBy
      (projectedLatticeBox (D q) movie) guard) :
    let U := Finset.univ.biUnion (fun p => (D p).finsetCells)
    ∃ S : LiteralMoviePorts M movie face (C + (M : ℕ)) bound true U,
      (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j) ∧
      Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
      ∃ e : Fin S.count ≃ κ, ∀ p, S.box p = D (e p) ∧ S.normal p = normal (e p) := by
  intro U
  have hApart : Pairwise fun p q => Disjoint (D p).finsetCells (D q).finsetCells := by
    intro p q hpq
    obtain ⟨j, hj⟩ := hSep hpq
    have hg : (D p).SeparatedBy (D q) guard := ⟨movie.succAbove j, hj⟩
    exact hg.disjoint_finsetCells hGuard
  obtain ⟨S, e, he⟩ := exists_literalMoviePorts_of_indexed M movie face (C + (M : ℕ)) bound true
    D normal hCount hNe hPos hPeriod
    (fun p j hj => by
      have h := hWidth p j hj
      exact ⟨(Int.ofNat_lt.mpr hC).trans_le h.1, by simpa only [Nat.cast_add] using h.2.le⟩)
    (fun p => hFace p) hApart
  refine ⟨S, ?_, ?_, e, he⟩
  · intro p j hj
    rw [(he p).1]
    exact (hWidth (e p) j (by simpa only [(he p).2] using hj)).1
  · intro p q hpq
    change (projectedLatticeBox (S.box p) movie).SeparatedBy (projectedLatticeBox (S.box q) movie) guard
    rw [(he p).1, (he q).1]
    exact hSep (fun h => hpq (e.injective h))

end ContinuousRectangleTilings.ProjectedArray

end

/-! Positive early-width cap outlets with a later-selected spatial gap.
The catalogue keeps the actual core and collar keys. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical







private theorem sumOutlet_union {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → Finset γ) (g : β → Finset γ) :
    (Finset.univ : Finset (α ⊕ β)).biUnion (Sum.elim f g) =
      Finset.univ.biUnion f ∪ Finset.univ.biUnion g := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | inl p => exact Or.inl ⟨p, hp⟩
    | inr p => exact Or.inr ⟨p, hp⟩
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · exact ⟨Sum.inl p, hp⟩
    · exact ⟨Sum.inr p, hp⟩

/-- Compile the wide auxiliary core together with the actual previously
emitted collar family. The tileable result is exactly their joint domain
minus the literal indexed outlets. -/
theorem AuxiliaryBasePrimitiveCover.exists_rosteredCapCoreWithCollars_p2mProof_153af91aed1f
    {P : Finset (Box 4)} {M : ℕ+} {C minimum bound : ℕ} {V : Finset (Site 3)}
    (H : AuxiliaryBasePrimitiveCover M minimum bound V)
    (emit : PrimitiveCapOutletEmitter P M C) (hC : 0 < C)
    (movie : Fin 4) (start : ℤ) (height late budget : ℕ)
    {ι : Type} [Fintype ι] (F : Finset (Site 4))
    (R : ι → HalfOpenLatticeBox 4) (normal : ι → Fin 3)
    (hHeight : 2 * C + (M : ℕ) ≤ height) (hCount : Fintype.card ι + bound ≤ budget)
    (hWide : ∀ p j, j ≠ H.normal p →
      (((2 * max C late + 2 * C + (M : ℕ)) +
        endpointAvoidanceWidth budget M (late + C + (M : ℕ)) : ℕ) : ℤ) ≤
          (H.box p).upper j - (H.box p).lower j)
    (hPeriod : ∀ p, (M : ℤ) ∣ (R p).upper (movie.succAbove (normal p)) - (R p).lower (movie.succAbove (normal p)))
    (hPos : ∀ p, (R p).lower (movie.succAbove (normal p)) < (R p).upper (movie.succAbove (normal p)))
    (hWidth : ∀ p j, j ≠ movie.succAbove (normal p) →
      (C : ℤ) ≤ (R p).upper j - (R p).lower j ∧ (R p).upper j - (R p).lower j < (C : ℤ) + (M : ℤ))
    (hTime : ∀ p, (R p).upper movie = start + (height : ℤ))
    (hSep : Pairwise fun p q => (projectedLatticeBox (R p) movie).SeparatedBy
      (projectedLatticeBox (R q) movie) (late : ℤ))
    (hSub : Finset.univ.biUnion (fun p => (R p).finsetCells) ⊆ F)
    (hTile : FiniteRegionTiling P (F \ Finset.univ.biUnion (fun p => (R p).finsetCells)))
    (hDis : Disjoint (extrudedRegion movie start height V) F) :
    ∃ Q : Fin H.count → HalfOpenLatticeBox 4,
    ∃ source : Finset (Site 4),
    ∃ T : LiteralMoviePorts M movie (start + (height : ℤ)) (C + (M : ℕ)) budget true source,
      let key := Fin H.count ⊕ ι
      let raw : key → HalfOpenLatticeBox 4 := Sum.elim Q R
      let axis : key → Fin 3 := Sum.elim H.normal normal
      source = Finset.univ.biUnion (fun p : key => (raw p).finsetCells) ∧
      (∀ p, let j := H.normal p
        (Q p).lower (movie.succAbove j) = (H.box p).lower j ∧
        (Q p).upper (movie.succAbove j) = (H.box p).upper j) ∧
      (∀ p, (Q p).finsetCells ⊆ extrudedRegion movie start height (H.box p).finsetCells) ∧
      (∀ p j, j ≠ H.normal p →
        (H.box p).lower j + (late : ℤ) ≤ (Q p).lower (movie.succAbove j) ∧
        (Q p).upper (movie.succAbove j) + (late : ℤ) ≤ (H.box p).upper j) ∧
      (∀ p j, j ≠ T.normal p → (C : ℤ) ≤ (T.box p).upper j - (T.box p).lower j) ∧
      Pairwise (fun p q => (T.footprint p).SeparatedBy (T.footprint q) (late : ℤ)) ∧
      (∃ e : Fin T.count ≃ key, ∀ p, T.box p = raw (e p) ∧ T.normal p = movie.succAbove (axis (e p))) ∧
      source ⊆ extrudedRegion movie start height V ∪ F ∧
      FiniteRegionTiling P ((extrudedRegion movie start height V ∪ F) \ source) := by
  let footprints (p : ι) := projectedLatticeBox (R p) movie
  obtain ⟨offset, hOffsets, hRead⟩ := H.exists_rosteredOutletWindows (ι := ι)
    Finset.univ footprints normal C late budget M.pos (by simpa using hCount)
    (fun p _ j hj => by
      have hh := (hWidth p (movie.succAbove j) (fun he => hj (Fin.succAbove_right_injective he))).2
      change (R p).upper (movie.succAbove j) - (R p).lower (movie.succAbove j) ≤ _
      push_cast
      omega) hWide
  have hEmit (p : Fin H.count) := emit (H.box p) (H.normal p) movie start height (offset p)
    (H.geometry p).supportPositive.le (H.geometry p).supportPeriod hHeight (hOffsets p)
  choose Q hQ using hEmit
  let projected (p : Fin H.count) := projectedLatticeBox (Q p) movie
  have hProjected (p : Fin H.count) (j : Fin 3) (hj : j ≠ H.normal p) :
      (projected p).lower j = (H.box p).lower j + offset p j ∧
      (projected p).upper j - (projected p).lower j ≤ ((C + (M : ℕ) : ℕ) : ℤ) := by
    have hLo := (hQ p).2.2.2.1 j hj
    have hUp := ((hQ p).2.2.2.2.1 (movie.succAbove j) (fun he => hj (Fin.succAbove_right_injective he))).2
    change (projected p).lower j - (H.box p).lower j = offset p j at hLo
    change (projected p).upper j - (projected p).lower j < (C : ℤ) + (M : ℤ) at hUp
    push_cast
    exact ⟨by omega, hUp.le⟩
  obtain ⟨hWalls, hCoreSep, hAcross⟩ := hRead projected hProjected
  let key := Fin H.count ⊕ ι
  let raw : key → HalfOpenLatticeBox 4 := Sum.elim Q R
  let axis : key → Fin 3 := Sum.elim H.normal normal
  have hAllSep : Pairwise fun p q : key => (projectedLatticeBox (raw p) movie).SeparatedBy
      (projectedLatticeBox (raw q) movie) (late : ℤ) := by
    intro p q hpq
    cases p with
    | inl p =>
      cases q with
      | inl q => exact hCoreSep (fun h => hpq (congrArg Sum.inl h))
      | inr q => exact hAcross p q (Finset.mem_univ q)
    | inr p =>
      cases q with
      | inl q =>
        have h : (projected q).SeparatedBy (footprints p) (late : ℤ) := hAcross q p (Finset.mem_univ p)
        obtain ⟨j, hJ⟩ := h
        exact ⟨j, hJ.symm⟩
      | inr q => exact hSep (fun h => hpq (congrArg Sum.inr h))
  have hAllPos (p : key) : (raw p).lower (movie.succAbove (axis p)) < (raw p).upper (movie.succAbove (axis p)) := by
    cases p with
    | inl p =>
      simpa only [raw, axis, Sum.elim_inl, (hQ p).1, (hQ p).2.1] using (H.geometry p).supportPositive
    | inr p => exact hPos p
  have hAllPeriod (p : key) :
      (M : ℤ) ∣ (raw p).upper (movie.succAbove (axis p)) - (raw p).lower (movie.succAbove (axis p)) := by
    cases p with
    | inl p =>
      simpa only [raw, axis, Sum.elim_inl, (hQ p).1, (hQ p).2.1] using (H.geometry p).supportPeriod
    | inr p => exact hPeriod p
  have hAllWidth (p : key) (j : Fin 4) (hj : j ≠ movie.succAbove (axis p)) :
      (C : ℤ) ≤ (raw p).upper j - (raw p).lower j ∧ (raw p).upper j - (raw p).lower j < (C : ℤ) + (M : ℤ) := by
    cases p with
    | inl p => exact (hQ p).2.2.2.2.1 j hj
    | inr p => exact hWidth p j hj
  have hAllTime (p : key) : (raw p).upper movie = start + (height : ℤ) := by
    cases p with
    | inl p => exact (hQ p).2.2.1
    | inr p => exact hTime p
  have hKeys : Fintype.card key ≤ budget := by
    rw [Fintype.card_sum, Fintype.card_fin, Nat.add_comm]
    exact (Nat.add_le_add_left H.count_le _).trans hCount
  obtain ⟨T, hWidths, hPairs, e, he⟩ := exists_literalTopPorts_of_protectedBoxes M movie
    (start + (height : ℤ)) C budget hC raw (fun p => movie.succAbove (axis p)) (late : ℤ)
    (Int.natCast_nonneg _) hKeys (fun p => Fin.succAbove_ne _ _) hAllPos hAllPeriod hAllWidth hAllTime hAllSep
  let coreFull (p : Fin H.count) := extrudedRegion movie start height (H.box p).finsetCells
  let coreSrc (p : Fin H.count) := (Q p).finsetCells
  have hCoreFull : Finset.univ.biUnion coreFull = extrudedRegion movie start height V := by
    change Finset.univ.biUnion (fun p => extrudedRegion movie start height (H.box p).finsetCells) = _
    rw [← extrudedRegion_biUnion, H.cover]
  obtain ⟨hCoreSub, _, hCoreTile, _⟩ := networkPrefix_disjointExportUnion Finset.univ coreFull coreSrc
    (fun _ _ _ _ hn => extrudedRegion_disjoint _ _ _ (H.disjoint hn))
    (fun p _ => (hQ p).2.2.2.2.2.1) (fun p _ => (hQ p).2.2.2.2.2.2)
  rw [hCoreFull] at hCoreSub hCoreTile
  have hSourceUnion : Finset.univ.biUnion (fun p => (raw p).finsetCells) =
      Finset.univ.biUnion coreSrc ∪ Finset.univ.biUnion (fun p => (R p).finsetCells) := by
    rw [← sumOutlet_union]
    exact Finset.biUnion_congr rfl (fun p _ => by cases p <;> rfl)
  refine ⟨Q, Finset.univ.biUnion (fun p => (raw p).finsetCells), T, rfl,
    (fun p => ⟨(hQ p).1, (hQ p).2.1⟩),
    (fun p => (hQ p).2.2.2.2.2.1), hWalls, hWidths, hPairs, ⟨e, he⟩, ?_, ?_⟩
  · rw [hSourceUnion]
    exact Finset.union_subset_union hCoreSub hSub
  · rw [hSourceUnion]
    have hExact :
        ((extrudedRegion movie start height V ∪ F) \ (Finset.univ.biUnion coreSrc ∪
          Finset.univ.biUnion (fun p => (R p).finsetCells))) =
        (extrudedRegion movie start height V \ Finset.univ.biUnion coreSrc) ∪
          (F \ Finset.univ.biUnion (fun p => (R p).finsetCells)) := by
      ext x
      have hCross₁ : x ∈ extrudedRegion movie start height V →
          x ∈ Finset.univ.biUnion (fun p => (R p).finsetCells) → False :=
        fun hx hy => Finset.disjoint_left.mp hDis hx (hSub hy)
      have hCross₂ : x ∈ Finset.univ.biUnion coreSrc → x ∈ F → False :=
        fun hx hy => Finset.disjoint_left.mp hDis (hCoreSub hx) hy
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [hExact]
    exact hCoreTile.union hTile (hDis.mono Finset.sdiff_subset Finset.sdiff_subset)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.exists_rosteredCapCoreWithCollars_p2mProof_153af91aed1f := @ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.exists_rosteredCapCoreWithCollars_p2mProof_153af91aed1f
