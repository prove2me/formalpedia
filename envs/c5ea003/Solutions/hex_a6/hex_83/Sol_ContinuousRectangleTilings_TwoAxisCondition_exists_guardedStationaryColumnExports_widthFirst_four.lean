-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_guardedStationaryColumnExports_widthFirst_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:49:35.942937+00:00
-- url     : https://prove2.me/submissions/1e30250c-d839-43e9-bc0f-6ac46427806a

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
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Theorems.hex_22.hex_ad.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_jointCollaredCapExports_widthFirst_four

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

/-! A stationary row tail with protected outlets and no additional array
birth. The live original array columns are the protected physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace ContinuousRectangleTilings

open ProjectedArray

theorem TwoAxisCondition.exists_guardedStationaryColumnExports_widthFirst_four_p2mProof_424d8b4072c0 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ heightFloor primitiveWidth : ℕ, ∃ radius : ℤ, 0 < radius ∧
      ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (F E : ι → HalfOpenLatticeBox 3)
        (movie : Fin 4) (start : ℤ) (height bound : ℕ) (space : ℤ),
      heightFloor ≤ height →
      (∀ p ∈ I, (F p).IsNestedIn (E p)) → (∀ p ∈ I, (E p).IsNestedIn B) →
      (∀ p ∈ I, ∀ j, (E p).lower j < (E p).upper j) →
      ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
      (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
        Q.SeparatedBy (E p) 0 → Q.SeparatedBy (F p) space) →
      let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
      let body := extrudedRegion movie start height (B.finsetCells \ I.biUnion (fun p => (F p).finsetCells))
      ∀ (cover : AuxiliaryBasePrimitiveCover M primitiveWidth bound core),
      (∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)) →
      ∃ U : Finset (Site 4), ∃ S : LiteralMoviePorts M movie (start + (height : ℤ))
          (C + (M : ℕ)) (bound + 6 * I.card) true U,
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, q ∈ I → (S.footprint p).SeparatedBy (F q) space) ∧
        U ⊆ body ∧ FiniteRegionTiling P (body \ U) := by
  classical
  obtain ⟨C, hC, hFloor, build⟩ := hP.exists_jointCollaredCapExports_widthFirst_four M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨heightFloor, radius, hRad, build⟩ := build guard hGuard
  let primitiveWidth := (2 * radius + (M : ℤ)).toNat + 1
  have hWidth : 2 * radius + (M : ℤ) < (primitiveWidth : ℤ) := by
    have hn : 0 ≤ 2 * radius + (M : ℤ) := by positivity
    dsimp only [primitiveWidth]
    rw [Nat.cast_add, Int.toNat_of_nonneg hn]
    omega
  refine ⟨heightFloor, primitiveWidth, radius, hRad, ?_⟩
  intro ι I B F E movie start height bound space hHeight hF hE hEPos hApart hAway core body cover collars
  let cover₀ : AuxiliaryBasePrimitiveCover M primitiveWidth bound (core \ ∅) :=
    cover.castRegion Finset.sdiff_empty.symm
  let offset := roundUpMultiple (M : ℕ) radius
  obtain ⟨hd, hl, hu⟩ := roundUpMultiple_spec M.pos radius
  change radius ≤ offset at hl
  change offset < radius + (M : ℤ) at hu
  let baseline (p : Fin cover₀.count) (j : Fin 3) := (cover₀.box p).lower j + offset
  have hBaseline (p : Fin cover₀.count) (j : Fin 3) (hj : j ≠ cover₀.normal p) :
      (cover₀.box p).lower j + radius ≤ baseline p j ∧
        baseline p j + radius < (cover₀.box p).upper j ∧
          (M : ℤ) ∣ baseline p j - (cover₀.box p).lower j := by
    have hp := (cover₀.geometry p).transverseFat j hj
    dsimp only [baseline]
    rw [add_sub_cancel_left]
    exact ⟨by omega, by omega, hd⟩
  obtain ⟨D, hShape, hSub, hSep, hLocal, _, hInside, hPos, _⟩ :=
    build I B E F movie start height primitiveWidth bound space ∅ hHeight
      (fun p hp => (hF p hp).finsetCells_subset) (fun p hp => (hE p hp).finsetCells_subset)
      hApart (Finset.empty_subset _) cover₀ baseline collars hBaseline
  let slots := Σ p : ↥I, Fin (collars p).count
  let keys := Fin cover₀.count ⊕ slots
  let normal (p : keys) := movie.succAbove (Sum.elim cover₀.normal (fun q : slots => (collars q.1).normal q.2) p)
  have hSlots : Fintype.card slots ≤ 6 * I.card := by
    change Fintype.card (Σ p : ↥I, Fin (collars p).count) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ p : ↥I, (6 : ℕ) := Finset.sum_le_sum (fun p _ => by rw [Fintype.card_fin]; exact (collars p).count_le)
      _ = 6 * I.card := by simp [Nat.mul_comm]
  have hCount : Fintype.card keys ≤ bound + 6 * I.card := by
    change Fintype.card (Fin cover₀.count ⊕ slots) ≤ _
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_le_add cover₀.count_le hSlots
  obtain ⟨S, _, hPortsSep, e, hRead⟩ :=
    exists_literalTopPorts_of_protectedBoxes M movie (start + (height : ℤ)) C (bound + 6 * I.card) hC
      D normal guard hGuard hCount (fun _ => Fin.succAbove_ne _ _)
      (fun p => (hShape p).2.2.1) (fun p => (hShape p).2.2.2.1)
      (fun p j hj => (hShape p).2.2.2.2.2 j hj) (fun p => (hShape p).2.2.2.2.1) hSep
  let primitive (p : keys) := Sum.elim cover₀.box (fun q : slots => (collars q.1).box q.2) p
  let footprint (p : keys) := projectedLatticeBox (D p) movie
  have hDP (p : keys) (j : Fin 4) : (D p).lower j < (D p).upper j := by
    by_cases hj : j = normal p
    · subst j
      exact (hShape p).2.2.1
    · exact sub_pos.mp ((Int.ofNat_lt.mpr hC).trans_le ((hShape p).2.2.2.2.2 j hj).1)
  have hFP (p : keys) (j : Fin 3) : (footprint p).lower j < (footprint p).upper j :=
    hDP p (movie.succAbove j)
  have hFoot (p : keys) : (footprint p).finsetCells ⊆ (primitive p).finsetCells :=
    projectedLatticeBox_cells_subset_of_extruded movie start height _ (hDP p movie) (hSub p)
  have hCore (p : Fin cover₀.count) : (cover₀.box p).finsetCells ⊆ core := by
    have h := Finset.subset_biUnion_of_mem (fun q => (cover₀.box q).finsetCells) (Finset.mem_univ p)
    rw [cover₀.cover] at h
    exact h.trans Finset.sdiff_subset
  have hCollar (p : slots) : ((collars p.1).box p.2).finsetCells ⊆ (E p.1.val).finsetCells := by
    refine Finset.Subset.trans ?_ (Finset.sdiff_subset :
      (E p.1.val).finsetCells \ (F p.1.val).finsetCells ⊆ (E p.1.val).finsetCells)
    rw [← (collars p.1).cover]
    exact (Finset.subset_biUnion_of_mem (fun q => ((collars p.1).box q).finsetCells)
      (Finset.mem_univ p.2)).trans Finset.subset_union_left
  have hClear (p : keys) (q : ι) (hq : q ∈ I) : (footprint p).SeparatedBy (F q) space := by
    have outside (hB : (footprint p).finsetCells ⊆ B.finsetCells)
        (hD : Disjoint (footprint p).finsetCells (E q).finsetCells) : (footprint p).SeparatedBy (F q) space := by
      apply hAway q hq _ (HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hFP p) hB) (hFP p)
      apply HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint (hFP p) (hEPos q hq)
      exact Set.disjoint_left.mpr fun v hv hw => Finset.disjoint_left.mp hD
        (((footprint p).mem_finsetCells_iff v).mpr hv) (((E q).mem_finsetCells_iff v).mpr hw)
    cases p with
    | inl p =>
      have hU := (hFoot (.inl p)).trans (hCore p)
      apply outside (hU.trans Finset.sdiff_subset)
      have hd : Disjoint core (I.biUnion fun t => (E t).finsetCells) := Finset.sdiff_disjoint
      exact hd.mono hU (Finset.subset_biUnion_of_mem (fun t => (E t).finsetCells) hq)
    | inr p =>
      by_cases he : p.1.val = q
      · subst q
        exact hLocal p
      · have hU := (hFoot (.inr p)).trans (hCollar p)
        exact outside (hU.trans (hE p.1.val p.1.property).finsetCells_subset)
          ((hApart p.1.property hq he).mono_left hU)
  have hEmpty : extrudedRegion movie start height (∅ : Finset (Site 3)) = ∅ := by
    ext u
    simp [mem_extrudedRegion]
  refine ⟨_, S, ?_, hPortsSep, ?_, ?_, ?_⟩
  · intro p j hj
    rw [(hRead p).1]
    exact (hShape (e p)).2.2.2.2.2 j (fun he => hj (he.trans (hRead p).2.symm))
  · intro p q hq
    change (projectedLatticeBox (S.box p) movie).SeparatedBy (F q) space
    rw [(hRead p).1]
    exact hClear (e p) q hq
  · simpa only [hEmpty, Finset.empty_union, body] using hInside
  · simpa only [hEmpty, Finset.empty_union, body] using hPos



end ContinuousRectangleTilings

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_guardedStationaryColumnExports_widthFirst_four_p2mProof_424d8b4072c0 := @ContinuousRectangleTilings.TwoAxisCondition.exists_guardedStationaryColumnExports_widthFirst_four_p2mProof_424d8b4072c0
