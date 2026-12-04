-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_jointCollaredCapExports_widthFirst_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:10:09.841583+00:00
-- url     : https://prove2.me/submissions/acc78659-4cc6-4ae4-a9c1-434c6f07a2aa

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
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
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Theorems.hex_48.hex_ce.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_protectedPrimitiveExports_at_baselines_widthFirst_four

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

/-! Join the actual outer cap core to its separate physical collars. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

/-- A disjoint family of enclosure complements and the interior collar
shells together leave exactly the original physical columns. -/
theorem collar_cores_cover_puncture {ι : Type*} (I : Finset ι) (base : Finset (Site 3))
    (outer inner : ι → Finset (Site 3))
    (hInside : ∀ p ∈ I, inner p ⊆ outer p) (hBase : ∀ p ∈ I, outer p ⊆ base)
    (hSep : (I : Set ι).PairwiseDisjoint outer) :
    let core := base \ I.biUnion outer
    let shell (p : ι) := outer p \ inner p
    Disjoint core (I.biUnion shell) ∧
    (I : Set ι).PairwiseDisjoint shell ∧
    core ∪ I.biUnion shell = base \ I.biUnion inner := by
  intro core shell
  refine ⟨?_, fun p hp q hq hn => (hSep hp hq hn).mono Finset.sdiff_subset Finset.sdiff_subset, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_sdiff.mp hv).1⟩)
  · ext u
    simp only [core, shell, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro (⟨hb, hO⟩ | ⟨p, hp, hu, hi⟩)
      · exact ⟨hb, fun ⟨p, hp, h⟩ => hO ⟨p, hp, hInside p hp h⟩⟩
      · refine ⟨hBase p hp hu, ?_⟩
        rintro ⟨q, hq, hv⟩
        by_cases h : p = q
        · subst q; exact hi hv
        · exact Finset.disjoint_left.mp (hSep hp hq h) hu (hInside q hq hv)
    · rintro ⟨hb, hI⟩
      by_cases hO : ∃ p ∈ I, u ∈ outer p
      · obtain ⟨p, hp, hu⟩ := hO
        exact Or.inr ⟨p, hp, hu, fun h => hI ⟨p, hp, h⟩⟩
      · exact Or.inl ⟨hb, hO⟩

/-- A positive cap core and positive collar shells assemble at one
literal height. The union of their actual ports remains reserved. -/
theorem extruded_capCollars_assemble {ι : Type*} {P : Finset (Box 4)}
    (I : Finset ι) (base : Finset (Site 3)) (outer inner : ι → Finset (Site 3))
    (hInside : ∀ p ∈ I, inner p ⊆ outer p) (hBase : ∀ p ∈ I, outer p ⊆ base)
    (hSep : (I : Set ι).PairwiseDisjoint outer)
    (movie : Fin 4) (start : ℤ) (height : ℕ) (corePorts : Finset (Site 4)) (ports : ι → Finset (Site 4)) :
    let core := extrudedRegion movie start height (base \ I.biUnion outer)
    let shell (p : ι) := extrudedRegion movie start height (outer p \ inner p)
    let all := extrudedRegion movie start height (base \ I.biUnion inner)
    let allPorts := corePorts ∪ I.biUnion ports
    corePorts ⊆ core → FiniteRegionTiling P (core \ corePorts) →
    (∀ p ∈ I, ports p ⊆ shell p) → (∀ p ∈ I, FiniteRegionTiling P (shell p \ ports p)) →
    Disjoint corePorts (I.biUnion ports) ∧ (I : Set ι).PairwiseDisjoint ports ∧ allPorts ⊆ all ∧
      FiniteRegionTiling P (all \ allPorts) := by
  intro core shell all allPorts hCore hCTile hPorts hTile
  obtain ⟨hA, hB, hCover⟩ := collar_cores_cover_puncture I base outer inner hInside hBase hSep
  have hUnionShell : I.biUnion shell = extrudedRegion movie start height (I.biUnion fun p => outer p \ inner p) :=
    (extrudedRegion_biUnion movie start height I (fun p => outer p \ inner p)).symm
  have hDisj : Disjoint core (I.biUnion shell) := by
    rw [hUnionShell]
    exact extrudedRegion_disjoint _ _ _ hA
  have hEq : core ∪ I.biUnion shell = all := by
    rw [hUnionShell]
    change _ = extrudedRegion movie start height (base \ I.biUnion inner)
    rw [← hCover]
    ext u
    simp only [core, Finset.mem_union, mem_extrudedRegion]
    tauto
  obtain ⟨hPortSub, hPortDisj, hSTile, _⟩ := networkPrefix_disjointExportUnion I shell ports
    (fun _ hp _ hq hn => extrudedRegion_disjoint _ _ _ (hB hp hq hn)) hPorts hTile
  have hPortsCross := hDisj.mono hCore hPortSub
  have hPart : (core \ corePorts) ∪ ((I.biUnion shell) \ I.biUnion ports) = all \ allPorts := by
    rw [← hEq]
    ext u
    simp only [allPorts, Finset.mem_union, Finset.mem_sdiff]
    have hX : u ∈ core → u ∉ I.biUnion ports := fun hl hr => Finset.disjoint_left.mp hDisj hl (hPortSub hr)
    have hY : u ∈ I.biUnion shell → u ∉ corePorts := fun hr hl => Finset.disjoint_left.mp hDisj (hCore hl) hr
    tauto
  refine ⟨hPortsCross, hPortDisj, ?_, ?_⟩
  · rw [← hEq]
    exact Finset.union_subset (hCore.trans Finset.subset_union_left) (hPortSub.trans Finset.subset_union_right)
  · rw [← hPart]
    exact hCTile.union hSTile (hDisj.mono Finset.sdiff_subset Finset.sdiff_subset)



end ContinuousRectangleTilings

end

/-! Select all cap-core and stationary-collar outlets at once. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_jointCollaredCapExports_widthFirst_four_p2mProof_66341d612fb0 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum : ℕ, ∃ radius : ℤ, 0 < radius ∧
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (E F : ι → HalfOpenLatticeBox 3)
      (movie : Fin 4) (start : ℤ) (height width bound : ℕ) (space : ℤ)
      (arrays : Finset (Site 3)) (hHeight : minimum ≤ height),
    (∀ p ∈ I, (F p).finsetCells ⊆ (E p).finsetCells) →
    (∀ p ∈ I, (E p).finsetCells ⊆ B.finsetCells) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
    arrays ⊆ core →
    ∀ (cover : AuxiliaryBasePrimitiveCover M width bound (core \ arrays))
      (base : Fin cover.count → Site 3)
      (S : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)),
    (∀ p j, j ≠ cover.normal p → (cover.box p).lower j + radius ≤ base p j ∧
      base p j + radius < (cover.box p).upper j ∧ (M : ℤ) ∣ base p j - (cover.box p).lower j) →
    let slots := Σ p : ↥I, Fin (S p).count
    let keys := Fin cover.count ⊕ slots
    let normal : keys → Fin 3 := Sum.elim cover.normal (fun p => (S p.1).normal p.2)
    let primitive : keys → HalfOpenLatticeBox 3 := Sum.elim cover.box (fun p => (S p.1).box p.2)
    ∃ Q : keys → HalfOpenLatticeBox 4,
      let removed := (Finset.univ : Finset keys).biUnion fun p => (Q p).finsetCells
      let incoming := extrudedRegion movie start height arrays
      let body := extrudedRegion movie start height (B.finsetCells \ I.biUnion fun p => (F p).finsetCells)
      (∀ p : keys, let i := movie.succAbove (normal p)
        (Q p).lower i = (primitive p).lower (normal p) ∧
        (Q p).upper i = (primitive p).upper (normal p) ∧
        (Q p).lower i < (Q p).upper i ∧ (M : ℤ) ∣ (Q p).upper i - (Q p).lower i ∧
        (Q p).upper movie = start + (height : ℤ) ∧
        (∀ j ≠ i, (C : ℤ) ≤ (Q p).upper j - (Q p).lower j ∧
          (Q p).upper j - (Q p).lower j < (C : ℤ) + (M : ℤ))) ∧
      (∀ p, (Q p).finsetCells ⊆ extrudedRegion movie start height (primitive p).finsetCells) ∧
      Pairwise (fun p q : keys => (projectedLatticeBox (Q p) movie).SeparatedBy
        (projectedLatticeBox (Q q) movie) guard) ∧
      (∀ p : slots, (projectedLatticeBox (Q (.inr p)) movie).SeparatedBy (F p.1.val) space) ∧
      Disjoint incoming removed ∧ incoming ∪ removed ⊆ body ∧
      FiniteRegionTiling P (body \ (incoming ∪ removed)) ∧
      (∀ p j, j ≠ normal p → (primitive p).lower j + guard ≤ (Q p).lower (movie.succAbove j) ∧
        (Q p).upper (movie.succAbove j) + guard ≤ (primitive p).upper j) := by
  classical
  obtain ⟨C, hC, hFloor, build⟩ :=
    hP.exists_protectedPrimitiveExports_at_baselines_widthFirst_four M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨radius, hRadius, build⟩ := build guard hGuard
  refine ⟨2 * C + (M : ℕ), radius, hRadius, ?_⟩
  intro ι I B E F movie start height width bound space arrays hHeight hInner hOuter hApart core
    hArrays cover base S hBase slots keys normal primitive
  let J : Finset keys := Finset.univ
  let location : keys → Site 3 := Sum.elim base (fun p => (S p.1).baseline p.2)
  let shell (p : ↥I) := (E p.val).finsetCells \ (F p.val).finsetCells
  have hCore (k : Fin cover.count) : (cover.box k).finsetCells ⊆ core \ arrays := by
    calc
      _ ⊆ Finset.univ.biUnion (fun q => (cover.box q).finsetCells) :=
        Finset.subset_biUnion_of_mem _ (Finset.mem_univ k)
      _ = _ := cover.cover
  have hCol (p : slots) : ((S p.1).box p.2).finsetCells ⊆ shell p.1 := by
    change _ ⊆ (E p.1.val).finsetCells \ (F p.1.val).finsetCells
    rw [← (S p.1).cover]
    exact (Finset.subset_biUnion_of_mem (fun q => ((S p.1).box q).finsetCells)
      (Finset.mem_univ p.2)).trans Finset.subset_union_left
  have hCoreCol (k : Fin cover.count) (p : slots) :
      Disjoint (cover.box k).finsetCells ((S p.1).box p.2).finsetCells := by
    have h : Disjoint core (I.biUnion fun p => (E p).finsetCells) := Finset.sdiff_disjoint
    exact h.mono ((hCore k).trans Finset.sdiff_subset)
      ((hCol p).trans (Finset.sdiff_subset.trans (Finset.subset_biUnion_of_mem (fun q => (E q).finsetCells) p.1.property)))
  have hDis (p q : keys) (hne : p ≠ q) : Disjoint (primitive p).finsetCells (primitive q).finsetCells := by
    cases p with
    | inl p =>
      cases q with
      | inl q => exact cover.disjoint (fun h => hne (congrArg Sum.inl h))
      | inr q => exact hCoreCol p q
    | inr p =>
      cases q with
      | inl q => exact (hCoreCol q p).symm
      | inr q =>
        obtain hEq | hNe := eq_or_ne p.1 q.1
        · rcases p with ⟨x, a⟩
          rcases q with ⟨y, b⟩
          change x = y at hEq
          subst y
          exact (S x).disjoint (fun h => hne (congrArg (fun k : Fin (S x).count => (Sum.inr (⟨x, k⟩ : slots) : keys)) h))
        · exact (hApart p.1.property q.1.property (fun h => hNe (Subtype.ext h))).mono
            ((hCol p).trans Finset.sdiff_subset) ((hCol q).trans Finset.sdiff_subset)
  have hSets : (J : Set keys).PairwiseDisjoint (fun p => (primitive p).cells) := by
    intro p _ q _ hne
    apply Set.disjoint_left.mpr
    intro u hp hq
    exact Finset.disjoint_left.mp (hDis p q hne)
      (((primitive p).mem_finsetCells_iff u).mpr hp) (((primitive q).mem_finsetCells_iff u).mpr hq)
  have hPos (p : keys) : (primitive p).lower (normal p) < (primitive p).upper (normal p) := by
    cases p with
    | inl p => exact (cover.geometry p).supportPositive
    | inr p => exact (S p.1).normal_pos p.2
  have hPeriod (p : keys) : (M : ℤ) ∣ (primitive p).upper (normal p) - (primitive p).lower (normal p) := by
    cases p with
    | inl p => exact (cover.geometry p).supportPeriod
    | inr p => exact (S p.1).periodic p.2
  have hLocations (p : keys) (j : Fin 3) (hj : j ≠ normal p) :
      (primitive p).lower j + radius ≤ location p j ∧
      location p j + radius < (primitive p).upper j ∧ (M : ℤ) ∣ location p j - (primitive p).lower j := by
    cases p with
    | inl p => exact hBase p j hj
    | inr p => exact (S p.1).baselines p.2 j hj
  obtain ⟨Q, hAll, hSep, hWalls⟩ := build J primitive normal location movie (fun _ => start) (fun _ => height)
    hSets (fun p _ => hLocations p) (fun p _ => hPos p) (fun p _ => hPeriod p) (fun _ _ => hHeight)
  have hOut (p : keys) := hAll p (Finset.mem_univ p)
  have fillFamily {α : Type} [Fintype α] (slot : α → keys) (hSlot : Function.Injective slot)
      (U : Finset (Site 3)) (hCover : (Finset.univ : Finset α).biUnion
        (fun p => (primitive (slot p)).finsetCells) = U) :
      let ports := (Finset.univ : Finset α).biUnion (fun p => (Q (slot p)).finsetCells)
      ports ⊆ extrudedRegion movie start height U ∧
        FiniteRegionTiling P (extrudedRegion movie start height U \ ports) := by
    let K : Finset α := Finset.univ
    let rooms (p : α) := extrudedRegion movie start height (primitive (slot p)).finsetCells
    let chosen (p : α) := (Q (slot p)).finsetCells
    have hRooms : (K : Set α).PairwiseDisjoint rooms := by
      intro p _ q _ hn
      exact extrudedRegion_disjoint _ _ _ (hDis _ _ (fun h => hn (hSlot h)))
    have hRoomsUnion : K.biUnion rooms = extrudedRegion movie start height U := by
      change K.biUnion (fun p => extrudedRegion movie start height (primitive (slot p)).finsetCells) = _
      rw [← extrudedRegion_biUnion, hCover]
    obtain ⟨hSub, _, hTile, _⟩ := networkPrefix_disjointExportUnion K rooms chosen hRooms
      (fun p _ => (hOut (slot p)).2.2.2.2.1) (fun p _ => (hOut (slot p)).2.2.2.2.2.1)
    rw [hRoomsUnion] at hSub hTile
    exact ⟨hSub, hTile⟩
  let incoming := extrudedRegion movie start height arrays
  let corePorts := (Finset.univ : Finset (Fin cover.count)).biUnion fun p => (Q (.inl p)).finsetCells
  let byCollar (p : ↥I) := (Finset.univ : Finset (Fin (S p).count)).biUnion
    fun f => (Q (.inr ⟨p, f⟩)).finsetCells
  let collarPorts (p : ι) := if hp : p ∈ I then byCollar ⟨p, hp⟩ else ∅
  have hCoreTile := fillFamily Sum.inl Sum.inl_injective (core \ arrays) cover.cover
  rw [extrudedRegion_sdiff_set] at hCoreTile
  have hCoreSub : incoming ∪ corePorts ⊆ extrudedRegion movie start height core := by
    refine Finset.union_subset ?_ (hCoreTile.1.trans Finset.sdiff_subset)
    intro u hu
    obtain ⟨hLo, hHi, hu⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hLo, hHi, hArrays hu⟩
  have hCoreDone : FiniteRegionTiling P (extrudedRegion movie start height core \ (incoming ∪ corePorts)) := by
    have he : (extrudedRegion movie start height core \ incoming) \ corePorts =
        extrudedRegion movie start height core \ (incoming ∪ corePorts) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [← he]
    exact hCoreTile.2
  have collars (p : ↥I) :
      byCollar p ⊆ extrudedRegion movie start height (shell p) ∧
      FiniteRegionTiling P (extrudedRegion movie start height (shell p) \ byCollar p) := by
    let face := (Finset.univ : Finset (Fin (S p).count)).biUnion fun q => ((S p).box q).finsetCells
    let edge := extrudedRegion movie start height (S p).direct
    let layer := extrudedRegion movie start height face
    have expand (q : Fin (S p).count) : primitive (.inr ⟨p, q⟩) = (S p).box q := rfl
    have hF := fillFamily (fun q => Sum.inr ⟨p, q⟩)
      (fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2) face (by simp only [expand, face])
    have hCover : layer ∪ edge = extrudedRegion movie start height (shell p) := by
      change layer ∪ edge = extrudedRegion movie start height ((E p.val).finsetCells \ (F p.val).finsetCells)
      rw [← (S p).cover]
      ext u
      simp only [layer, edge, face, mem_extrudedRegion, Finset.mem_union]
      tauto
    have hD : Disjoint layer edge := extrudedRegion_disjoint _ _ _ (S p).directDisjoint
    refine ⟨?_, ?_⟩
    · change byCollar p ⊆ _
      rw [← hCover]
      exact hF.1.trans Finset.subset_union_left
    · rw [← hCover]
      have hSplit : (layer ∪ edge) \ byCollar p = (layer \ byCollar p) ∪ edge := by
        ext u
        have hd : u ∈ edge → u ∉ byCollar p := fun he hp => Finset.disjoint_left.mp hD (hF.1 hp) he
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      rw [hSplit]
      exact hF.2.union (S p).positive (hD.mono_left Finset.sdiff_subset)
  obtain ⟨hAllDisj, _, hSub, hTile⟩ := extruded_capCollars_assemble I B.finsetCells
    (fun p => (E p).finsetCells) (fun p => (F p).finsetCells) hInner hOuter hApart
    movie start height (incoming ∪ corePorts) collarPorts hCoreSub hCoreDone
    (fun p hp => by simpa only [collarPorts, dif_pos hp] using (collars ⟨p, hp⟩).1)
    (fun p hp => by simpa only [collarPorts, dif_pos hp] using (collars ⟨p, hp⟩).2)
  have hRead : (J.biUnion fun p => (Q p).finsetCells) = corePorts ∪ I.biUnion collarPorts := by
    ext u
    simp only [J, corePorts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp⟩
      cases p with
      | inl p => exact Or.inl ⟨p, hp⟩
      | inr p =>
        right
        refine ⟨p.1.val, p.1.property, ?_⟩
        rw [show collarPorts p.1.val = byCollar p.1 from dif_pos p.1.property]
        exact Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, hp⟩
    · rintro (⟨p, hp⟩ | ⟨p, hp, hu⟩)
      · exact ⟨.inl p, hp⟩
      · rw [show collarPorts p = byCollar ⟨p, hp⟩ from dif_pos hp] at hu
        obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu
        exact ⟨.inr ⟨⟨p, hp⟩, q⟩, hq⟩
  refine ⟨Q, ?_, (fun p => (hOut p).2.2.2.2.1), ?_, ?_, ?_, ?_, ?_,
    fun p j hj => hWalls p (Finset.mem_univ p) j hj⟩
  · intro p
    have h := hOut p
    have hlo := h.1
    have hhi := h.2.1
    refine ⟨hlo, hhi, ?_, ?_, h.2.2.1, h.2.2.2.1⟩
    · rw [hlo, hhi]
      exact hPos p
    · rw [hlo, hhi]
      exact hPeriod p
  · exact fun _ _ h => hSep (Finset.mem_univ _) (Finset.mem_univ _) h
  · intro p
    exact (S p.1).clear p.2 _ (hOut (.inr p)).2.2.2.2.2.2.2
  · change Disjoint incoming (J.biUnion fun p => (Q p).finsetCells)
    rw [hRead]
    exact Finset.disjoint_union_right.mpr
      ⟨Finset.sdiff_disjoint.symm.mono_right hCoreTile.1,
        hAllDisj.mono_left Finset.subset_union_left⟩
  · change incoming ∪ (J.biUnion fun p => (Q p).finsetCells) ⊆ _
    rw [hRead, ← Finset.union_assoc]
    exact hSub
  · change FiniteRegionTiling P (_ \ (incoming ∪ (J.biUnion fun p => (Q p).finsetCells)))
    rw [hRead, ← Finset.union_assoc]
    exact hTile



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_jointCollaredCapExports_widthFirst_four_p2mProof_66341d612fb0 := @ContinuousRectangleTilings.TwoAxisCondition.exists_jointCollaredCapExports_widthFirst_four_p2mProof_66341d612fb0
