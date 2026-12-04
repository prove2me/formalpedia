-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_preparedCollaredCapPorts_far_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:47:46.812192+00:00
-- url     : https://prove2.me/submissions/7d7045e6-afc2-43dc-947d-c313b7b35b77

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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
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
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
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

/-! Literal outlets of the prepared cap chart, including protected
array footprints among the actual collar interiors. -/

set_option autoImplicit false
set_option maxHeartbeats 9900000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem TwoAxisCondition.exists_preparedCollaredCapPorts_far_four_p2mProof_a6c5f6a0352b {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum : ℕ, ∃ radius : ℤ, 0 < radius ∧
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (E F : ι → HalfOpenLatticeBox 3)
      (movie : Fin 4) (start : ℤ) (height width limit count pad : ℕ) (space : ℤ) (far : ℕ),
    let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
    let physical := I.biUnion (fun p => (F p).finsetCells)
    ∀ (H : AuxiliaryBasePrimitiveCover M width limit core)
      (baseline : Fin H.count → Site 3)
      (S : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)),
    let slots := Σ p : ↥I, Fin (S p).count
    let keys := Fin H.count ⊕ slots
    let own : keys → Fin 3 := Sum.elim H.normal (fun p => (S p.1).normal p.2)
    let box : keys → HalfOpenLatticeBox 3 := Sum.elim H.box (fun p => (S p.1).box p.2)
    I.card ≤ count → minimum ≤ height →
    (∀ p ∈ I, (F p).IsNestedIn (E p) ∧ (E p).IsNestedIn B ∧ ∀ j, (E p).lower j < (E p).upper j) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    (∀ p, ∀ j ≠ H.normal p, (H.box p).lower j + radius ≤ baseline p j ∧
      baseline p j + radius < (H.box p).upper j ∧ (M : ℤ) ∣ baseline p j - (H.box p).lower j) →
    (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
      Q.SeparatedBy (E p) 0 → Q.SeparatedBy (F p) space) →
    (∀ p : keys, let j := own p
      (pad : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      ((box p).lower j = B.lower j ∨ (pad : ℤ) ≤ (box p).lower j - B.lower j) ∧
      ((box p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (box p).upper j) ∧
      ((far : ℤ) ≤ (box p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (box p).upper j)) →
    ∃ U : Finset (Site 4), ∃ ports : LiteralMoviePorts M movie (start + (height : ℤ)) (C + (M : ℕ))
      (limit + 6 * count) true U,
    let body := extrudedRegion movie start height (B.finsetCells \ physical)
    (0 < H.count → 0 < ports.count) ∧
    (∀ p j, j ≠ ports.normal p → (C : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j) ∧
    Pairwise (fun p q => (ports.footprint p).SeparatedBy (ports.footprint q) guard) ∧
    (∀ p q, q ∈ I → (ports.footprint p).SeparatedBy (F q) space) ∧
    (∀ p (q : ↥I), (S q).count = 0 → (ports.footprint p).SeparatedBy (E q.val) 0) ∧
    (∀ p j, movie.succAbove j ≠ ports.normal p →
      B.lower j + guard ≤ (ports.footprint p).lower j ∧ (ports.footprint p).upper j + guard ≤ B.upper j) ∧
    (∀ p j, movie.succAbove j = ports.normal p →
      (pad : ℤ) ≤ (ports.footprint p).upper j - (ports.footprint p).lower j ∧
      ((ports.footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (ports.footprint p).lower j - B.lower j) ∧
      ((ports.footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (ports.footprint p).upper j) ∧
      ((far : ℤ) ≤ (ports.footprint p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (ports.footprint p).upper j)) ∧
    U ⊆ body ∧ FiniteRegionTiling P (body \ U) := by
  obtain ⟨C, hC, hFloor, choose⟩ := hP.exists_jointCollaredCapExports_widthFirst_four M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨minimum, radius, hRadius, fill⟩ := choose guard hGuard
  refine ⟨minimum, radius, hRadius, ?_⟩
  intro ι I B E F movie start height width limit count pad space far core physical H baseline S slots keys own box
    hCount hMin hNest hSep hBase hOutside hNormal
  have hCor : core = core \ (∅ : Finset (Site 3)) := Finset.sdiff_empty.symm
  let H' := H.castRegion hCor
  obtain ⟨Q, hShape, hPiece, hPair, hLocal, _, hSub, hTile, hWalls⟩ := fill I B E F movie start height
    width limit space ∅ hMin (fun p hp => (hNest p hp).1.finsetCells_subset)
    (fun p hp => (hNest p hp).2.1.finsetCells_subset) hSep (Finset.empty_subset _) H' baseline S hBase
  let normal (p : keys) : Fin 4 := movie.succAbove (own p)
  have hN : Fintype.card keys ≤ limit + 6 * count := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    have hn : (∑ p : ↥I, Fintype.card (Fin (S p).count)) ≤ 6 * I.card := by
      calc
        _ ≤ ∑ _ : ↥I, 6 := Finset.sum_le_sum fun p _ => by simpa only [Fintype.card_fin] using (S p).count_le
        _ = _ := by simp [Nat.mul_comm]
    exact Nat.add_le_add H.count_le (hn.trans (Nat.mul_le_mul_left 6 hCount))
  obtain ⟨ports, hWidths, hPortPair, e, he⟩ :=
    exists_literalTopPorts_of_protectedBoxes M movie (start + (height : ℤ)) C (limit + 6 * count) hC
      Q normal guard hGuard hN (fun _ => Fin.succAbove_ne _ _)
      (fun p => (hShape p).2.2.1) (fun p => (hShape p).2.2.2.1)
      (fun p j hj => (hShape p).2.2.2.2.2 j hj) (fun p => (hShape p).2.2.2.2.1) hPair
  let foot (p : keys) := projectedLatticeBox (Q p) movie
  have hPos (p : keys) (j : Fin 4) : (Q p).lower j < (Q p).upper j := by
    by_cases h : j = normal p
    · subst j
      exact (hShape p).2.2.1
    · exact sub_pos.mp ((Int.ofNat_lt.mpr hC).trans_le ((hShape p).2.2.2.2.2 j h).1)
  have hFootPos (p : keys) (j : Fin 3) : (foot p).lower j < (foot p).upper j := hPos p (movie.succAbove j)
  have hFootSub (p : keys) : (foot p).finsetCells ⊆ (box p).finsetCells :=
    projectedLatticeBox_cells_subset_of_extruded movie start height _ (hPos p movie) (hPiece p)
  have hCore (p : Fin H.count) : (H.box p).finsetCells ⊆ core := by
    calc
      _ ⊆ Finset.univ.biUnion (fun q => (H.box q).finsetCells) :=
        Finset.subset_biUnion_of_mem _ (Finset.mem_univ p)
      _ = core := H.cover
  have hCollar (p : slots) : ((S p.1).box p.2).finsetCells ⊆ (E p.1.val).finsetCells := by
    calc
      _ ⊆ (Finset.univ.biUnion (fun q => ((S p.1).box q).finsetCells)) ∪ (S p.1).direct :=
        (Finset.subset_biUnion_of_mem _ (Finset.mem_univ p.2)).trans Finset.subset_union_left
      _ = (E p.1.val).finsetCells \ (F p.1.val).finsetCells := (S p.1).cover
      _ ⊆ (E p.1.val).finsetCells := Finset.sdiff_subset
  have hHost (p : keys) : (box p).finsetCells ⊆ B.finsetCells := by
    rcases p with p | p
    · exact (hCore p).trans Finset.sdiff_subset
    · exact (hCollar p).trans (hNest p.1.val p.1.property).2.1.finsetCells_subset
  have hSafe (p : keys) (q : ι) (hq : q ∈ I) : (foot p).SeparatedBy (F q) space := by
    have outside (hDis : Disjoint (foot p).finsetCells (E q).finsetCells) : (foot p).SeparatedBy (F q) space := by
      apply hOutside q hq _ (HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hFootPos p)
        ((hFootSub p).trans (hHost p))) (hFootPos p)
      apply HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint (hFootPos p) (hNest q hq).2.2
      exact Set.disjoint_left.mpr fun u hu hv => Finset.disjoint_left.mp hDis
        (((foot p).mem_finsetCells_iff u).mpr hu) (((E q).mem_finsetCells_iff u).mpr hv)
    rcases p with p | p
    · have hd : Disjoint core (I.biUnion fun t => (E t).finsetCells) := Finset.sdiff_disjoint
      exact outside (hd.mono ((hFootSub (.inl p)).trans (hCore p))
        (Finset.subset_biUnion_of_mem (fun t => (E t).finsetCells) hq))
    · by_cases h : p.1.val = q
      · subst q
        exact hLocal p
      · exact outside ((hSep p.1.property hq h).mono_left ((hFootSub (.inr p)).trans (hCollar p)))
  have hTransfer (p : Fin ports.count) : ports.footprint p = foot (e p) := by
    change projectedLatticeBox (ports.box p) movie = projectedLatticeBox (Q (e p)) movie
    rw [(he p).1]
  have hNoOutlet (p : keys) (q : ↥I) (hq : (S q).count = 0) :
      (foot p).SeparatedBy (E q.val) 0 := by
    apply HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint (hFootPos p) (hNest q.val q.property).2.2
    have hd : Disjoint (foot p).finsetCells (E q.val).finsetCells := by
      rcases p with p | p
      · have hd : Disjoint core (I.biUnion fun t => (E t).finsetCells) := Finset.sdiff_disjoint
        exact hd.mono ((hFootSub (.inl p)).trans (hCore p))
          (Finset.subset_biUnion_of_mem (fun t => (E t).finsetCells) q.property)
      · by_cases h : p.1.val = q.val
        · have he : p.1 = q := Subtype.ext h
          have hz : (S p.1).count = 0 := he.symm ▸ hq
          exact ((Nat.not_lt_zero p.2.val) (hz ▸ p.2.isLt)).elim
        · exact (hSep p.1.property q.property h).mono_left ((hFootSub (.inr p)).trans (hCollar p))
    exact Set.disjoint_left.mpr fun u hu hv => Finset.disjoint_left.mp hd
      (((foot p).mem_finsetCells_iff u).mpr hu) (((E q.val).mem_finsetCells_iff u).mpr hv)
  have hBounds (p : keys) (j : Fin 3) (hj : j = own p) :
      (foot p).lower j = (box p).lower j ∧ (foot p).upper j = (box p).upper j := by
    subst j
    exact ⟨(hShape p).1, (hShape p).2.1⟩
  have hHostPos (p : keys) (j : Fin 3) : (box p).lower j < (box p).upper j := by
    by_cases hj : j = own p
    · obtain ⟨hl, hu⟩ := hBounds p j hj
      rw [← hl, ← hu]
      exact hFootPos p j
    · have hn := hWalls p j hj
      have hf := hFootPos p j
      change (box p).lower j + guard ≤ (foot p).lower j ∧ (foot p).upper j + guard ≤ (box p).upper j at hn
      omega
  refine ⟨_, ports, ?_, hWidths, hPortPair, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hH
    exact Nat.zero_lt_of_lt (e.symm (Sum.inl ⟨0, hH⟩)).isLt
  · intro p q hq
    rw [hTransfer p]
    exact hSafe (e p) q hq
  · intro p q hq
    rw [hTransfer p]
    exact hNoOutlet (e p) q hq
  · intro p j hj
    have hOwn : j ≠ own (e p) := fun h => hj ((congrArg movie.succAbove h).trans (he p).2.symm)
    have hB := (HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hHostPos (e p)) (hHost (e p))) j
    have hw := hWalls (e p) j hOwn
    rw [hTransfer p]
    change (box (e p)).lower j + guard ≤ (foot (e p)).lower j ∧
      (foot (e p)).upper j + guard ≤ (box (e p)).upper j at hw
    exact ⟨by omega, by omega⟩
  · intro p j hj
    have hOwn : j = own (e p) := Fin.succAbove_right_injective (hj.trans (he p).2)
    obtain ⟨hl, hu⟩ := hBounds (e p) j hOwn
    rw [hTransfer p, hl, hu]
    exact hOwn.symm ▸ hNormal (e p)
  · simpa only [show extrudedRegion movie start height (∅ : Finset (Site 3)) = ∅ by simp [extrudedRegion],
      Finset.empty_union] using hSub
  · simpa only [show extrudedRegion movie start height (∅ : Finset (Site 3)) = ∅ by simp [extrudedRegion],
      Finset.empty_union] using hTile



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_preparedCollaredCapPorts_far_four_p2mProof_a6c5f6a0352b := @ContinuousRectangleTilings.TwoAxisCondition.exists_preparedCollaredCapPorts_far_four_p2mProof_a6c5f6a0352b
