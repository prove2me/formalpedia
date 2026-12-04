-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveRoutedChart_of_localDegree_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:56:12.459485+00:00
-- url     : https://prove2.me/submissions/a6024ad5-324d-4fef-917c-a2038825057a

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_0e.hex_d6.Def_RectangleTilingsRoutedFatComplex
import Definitions.hex_c1.hex_fd.Def_RectangleTilingsLocallyBoundedRoutedChart
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_c8.hex_38.Def_RectangleTilingsFatComplexAssembly
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_6a.hex_16.Def_RectangleTilingsBoundedHoleSchedule

/-! Simultaneous positive routing and exact fragment charges in a fat complex. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators






/-- Small terminal bridges and large collector links can use different
charge catalogues, with a separate width requirement at each interface. -/
theorem TwoAxisCondition.exists_positive_fatComplexTransfers_by_label {P : Finset (Box 3)} {τ : Type*}
    (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a)
    (haM : Nat.ModEq M a 1) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (catalogue : τ → Finset (RectangleChargeRing P)) :
    ∃ capacity : τ → ℕ, ∀ {V : Type} [LinearOrder V]
      (cell : V → HalfOpenLatticeBox 3) (hole : V → Finset (Site 3))
      (f : V → V → RectangleChargeRing P) (label : V × V → τ),
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
      (∀ v k, 2 * ((a * M : ℕ) : ℤ) ≤ (cell v).upper k - (cell v).lower k) →
      (∀ u v, f u v ≠ 0 → u < v) →
      (∀ e : V × V, f e.1 e.2 ≠ 0 → f e.1 e.2 ∈ catalogue (label e)) →
      ∀ (W : ∀ e : V × V, f e.1 e.2 ≠ 0 → OrientedFatFaceFrame cell (a * M) e.1 e.2)
        (gap : ℕ),
      (∀ e h k, k ≠ (W e h).frame.axis →
        ((capacity (label e) * (a * M + M + gap) : ℕ) : ℤ) ≤
          (W e h).frame.box.upper k - (W e h).frame.box.lower k) →
      (∀ e h, Disjoint (W e h).frame.box.finsetCells (hole e.1 ∪ hole e.2)) →
      ∃ A : V × V → Finset (Site 3),
        (Pairwise fun e e' => Disjoint (A e) (A e')) ∧
        (∀ e, A e ⊆ ((cell e.1).finsetCells \ hole e.1) ∪ ((cell e.2).finsetCells \ hole e.2)) ∧
        (∀ e, FiniteRegionTiling P (A e)) ∧
        (∀ e v, finiteRegionCharge P (((cell v).finsetCells \ hole v) ∩ A e) =
          (if v = e.2 then f e.1 e.2 else 0) - (if v = e.1 then f e.1 e.2 else 0)) ∧
        (∀ e h, ∃ T : DirectedFacePacket (K := capacity (label e)) P (W e h) (f e.1 e.2) gap, A e = T.region) ∧
        (∀ e, f e.1 e.2 = 0 → A e = ∅) := by
  classical
  choose capacity choosePacket using (fun tag => hP.exists_uniform_directedFacePackets M a hMpos ha haM hM (catalogue tag))
  refine ⟨capacity, fun {V} _ cell hole f label hCell hWidth hOrdered hMem W gap hFrame hClear => ?_⟩
  let packet (e : V × V) (h : f e.1 e.2 ≠ 0) :
      DirectedFacePacket (K := capacity (label e)) P (W e h) (f e.1 e.2) gap :=
    Classical.choice (choosePacket (label e) cell (W e h) _ (hMem e h) gap (hFrame e h))
  exact positive_fatComplexTransfers_of_packets hMpos ha cell hole f hCell hWidth hOrdered W gap
    (fun e => capacity (label e)) packet hClear



end ContinuousRectangleTilings

end

/-! Route charges from a fixed finite edge alphabet through a chart of
unbounded size. The positive local hole filler only sees the degree of
the routed subgraph, so its minimum widths do not grow with path length. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

namespace RoutedFragmentHoles.Family

variable {V E : Type} [Fintype E] {P : Finset (Box 3)} {cell : V → HalfOpenLatticeBox 3} {M a K gap : ℕ}
    (F : Family (E := E) P cell M a K gap)





theorem indices_card_le_incident_mul (v : V) :
    (F.indices v).card ≤ (F.incidentEdges v).card * K := by
  let incident := F.incidentEdges v
  let embed (p : ↥(F.indices v)) : Σ e : ↥incident, Fin (F.packet e.val).count :=
    ⟨⟨p.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((F.outer p.val.1).key_pair v).mp ((F.mem_indices v p.val).mp p.property)⟩⟩, p.val.2⟩
  have hinj : Function.Injective embed := by
    intro x y h
    apply Subtype.ext
    have g := congrArg
      (fun p : (Σ e : ↥incident, Fin (F.packet e.val).count) => (⟨p.1.val, p.2⟩ : F.Index)) h
    exact g
  calc
    (F.indices v).card = Fintype.card ↥(F.indices v) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Σ e : ↥incident, Fin (F.packet e.val).count) := Fintype.card_le_of_injective embed hinj
    _ = ∑ e : ↥incident, (F.packet e.val).count := by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    _ ≤ ∑ _e : ↥incident, K := Finset.sum_le_sum fun e _ => (F.packet e.val).count_le
    _ = incident.card * K := by simp [Finset.sum_const]

theorem all_count_le_incident_mul {ι : Type} (old : Finset ι) (v : V) :
    (F.allIndices old v).card ≤ old.card + (F.incidentEdges v).card * K := by
  rw [allIndices, Finset.card_disjSum]
  exact Nat.add_le_add_left (F.indices_card_le_incident_mul v) _

end RoutedFragmentHoles.Family

theorem TwoAxisCondition.exists_positiveRoutedChart_of_localDegree_three_p2mProof_588d121a0341 {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum a : ℕ,
    0 < minimum ∧ minimum ≤ a ∧ Nat.ModEq (M : ℕ) a 1 ∧
    ∀ degree oldCount oldBound : ℕ, ∀ Q : Finset (RectangleChargeRing P),
    ∃ K gap room : ℕ, 0 < room ∧
    ∀ {V ι : Type} [Fintype V] [LinearOrder V] (cell : V → HalfOpenLatticeBox 3)
      (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3)
      (f : V → V → RectangleChargeRing P),
    (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
    (∀ v j, (room : ℤ) ≤ (cell v).upper j - (cell v).lower j) →
    (∀ v, (old v).card ≤ oldCount) →
    (∀ v p, p ∈ old v → (H v p).IsNestedIn (cell v)) →
    (∀ v p, p ∈ old v → ∀ j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
      (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) →
    (∀ v p, p ∈ old v → ∀ j,
      ((H v p).lower j = (cell v).lower j ∨ (gap : ℤ) ≤ (H v p).lower j - (cell v).lower j) ∧
      ((H v p).upper j = (cell v).upper j ∨ (gap : ℤ) ≤ (cell v).upper j - (H v p).upper j)) →
    (∀ v, (old v : Set ι).Pairwise fun p q => (H v p).SeparatedBy (H v q) (gap : ℤ)) →
    (∀ u v, f u v ≠ 0 → u < v) →
    (∀ e : V × V, f e.1 e.2 ≠ 0 → f e.1 e.2 ∈ Q) →
    (∀ v, ((Finset.univ : Finset (V × V)).filter
      (fun e => f e.1 e.2 ≠ 0 ∧ (v = e.1 ∨ v = e.2))).card ≤ degree) →
    (∀ v, (∑ u, f u v) - (∑ u, f v u) =
      finiteRegionCharge P ((cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells))) →
    ∀ frame : ∀ e : V × V, f e.1 e.2 ≠ 0 → OrientedFatFaceFrame cell (a * M + gap) e.1 e.2,
    (∀ e h j, j ≠ (frame e h).frame.axis →
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        (frame e h).frame.box.upper j - (frame e h).frame.box.lower j) →
    (∀ e h, Disjoint (frame e h).frame.box.finsetCells
      ((old e.1).biUnion (fun p => (H e.1 p).finsetCells) ∪
        (old e.2).biUnion (fun p => (H e.2 p).finsetCells))) →
    FiniteRegionTiling P (Finset.univ.biUnion (fun v =>
      (cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells))) := by
  classical
  obtain ⟨D, hD, getPhysical⟩ := hP.exists_boundedPhysicalHoleFiller_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, getPhysical⟩ := getPhysical M hM hDM
  let a := (minimum + 1) * (M : ℕ) + 1
  have hMinA : minimum ≤ a := by
    have h := Nat.mul_le_mul_left (minimum + 1) M.pos
    dsimp only [a]
    omega
  have ha := hMin.trans_le hMinA
  have haM : Nat.ModEq (M : ℕ) a 1 := by simp [Nat.ModEq, a, Nat.add_mod]
  refine ⟨minimum, a, hMin, hMinA, haM, fun degree oldCount oldBound Q => ?_⟩
  obtain ⟨K, place⟩ := hP.exists_positive_fatComplexTransfers_by_label (τ := Unit)
    M a M.pos ha haM hM (fun _ => Q)
  let k := K ()
  obtain ⟨margin, separation, room₀, fill⟩ := getPhysical (oldCount + degree * k)
    (max oldBound (2 * (a * M)))
  let gap := max margin separation
  let room := max room₀ (2 * (a * M + gap))
  have hAM : 0 < a * (M : ℕ) := Nat.mul_pos ha M.pos
  refine ⟨k, gap, room, by dsimp only [room]; omega, ?_⟩
  intro V ι inst instL cell old H f hDis hRoom hCount hNested hThickness hBoundary hOldSep
    hOrdered hAlphabet hDegree hBalance frame hSlot hClear
  let hole (v : V) := (old v).biUnion (fun p => (H v p).finsetCells)
  let U (v : V) := (cell v).finsetCells \ hole v
  have hSubDis : Pairwise fun v w => Disjoint (U v) (U w) := by
    intro v w hvw
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Set.disjoint_left.mp (hDis hvw)
      (((cell v).mem_finsetCells_iff u).mp (Finset.mem_sdiff.mp hu).1)
      (((cell w).mem_finsetCells_iff u).mp (Finset.mem_sdiff.mp hv).1)
  have hWide (v : V) (j : Fin 3) :
      2 * ((a * M + gap : ℕ) : ℤ) ≤ (cell v).upper j - (cell v).lower j :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans (hRoom v j)
  let inner (e : V × V) (h : f e.1 e.2 ≠ 0) := (frame e h).trim (a * M) gap le_rfl
  obtain ⟨cross, hPair, hSub, hTile, hRead, hFrom, hInactive⟩ := place cell hole f (fun _ => ())
    hDis (fun v j => by have h := hWide v j; push_cast at h ⊢; omega) hOrdered
    hAlphabet inner gap
    (fun e h j hj => by
      change _ ≤ ((frame e h).frame.trim (a * M) gap le_rfl).box.upper j -
        ((frame e h).frame.trim (a * M) gap le_rfl).box.lower j
      rw [(frame e h).frame.trim_tangent_width (a * M) gap le_rfl hj]
      have hs := hSlot e h j hj
      change ((k * (a * M + M + gap) : ℕ) : ℤ) ≤
        (frame e h).frame.box.upper j - (frame e h).frame.box.lower j - 2 * (gap : ℤ)
      omega)
    (fun e h => (hClear e h).mono_left (RoutedFragmentHoles.trim_box_subset (frame e h)))
  apply fatComplex_assemble_of_literal_transfers U hSubDis f hBalance cross hPair hSub hTile hRead
  intro v hZero
  let edges := (Finset.univ : Finset (V × V)).filter (fun e => f e.1 e.2 ≠ 0)
  have active (e : ↥edges) : f e.val.1 e.val.2 ≠ 0 := (Finset.mem_filter.mp e.property).2
  choose packet hRegion using (fun e : ↥edges => hFrom e.val (active e))
  let F : RoutedFragmentHoles.Family (E := ↥edges) P cell M a k gap :=
    { source := fun e => e.val.1
      target := fun e => e.val.2
      outer := fun e => frame e.val (active e)
      charge := fun e => f e.val.1 e.val.2
      packet := packet }
  have hRegions : Finset.univ.biUnion (fun e : ↥edges => (F.packet e).region) = Finset.univ.biUnion cross := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, hu⟩
      exact ⟨e.val, (hRegion e).symm ▸ hu⟩
    · rintro ⟨e, hu⟩
      have he : e ∈ edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hz => (Finset.notMem_empty u) (hInactive e hz ▸ hu)⟩
      exact ⟨⟨e, he⟩, (hRegion ⟨e, he⟩) ▸ hu⟩
  have hLoc : (F.incidentEdges v).card ≤ degree := by
    let there := (Finset.univ : Finset (V × V)).filter
      (fun e => f e.1 e.2 ≠ 0 ∧ (v = e.1 ∨ v = e.2))
    have hMap : Set.MapsTo (fun e : ↥edges => e.val) (F.incidentEdges v : Set ↥edges)
        (there : Set (V × V)) := by
      intro e he
      change e ∈ F.incidentEdges v at he
      have hEnd : v = e.val.1 ∨ v = e.val.2 := (F.mem_incidentEdges v e).mp he
      change e.val ∈ there
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, active e, hEnd⟩
    exact (Finset.card_le_card_of_injOn Subtype.val hMap Subtype.val_injective.injOn).trans (hDegree v)
  have hOuter := F.outer_disjoint_of_ordered (by omega : 0 < a * M + gap) hWide hDis
    (fun e => hOrdered e.val.1 e.val.2 (active e)) (fun e e' he => Subtype.ext he)
  have hAvoid : ∀ e, Disjoint (F.outer e).frame.box.finsetCells (hole (F.source e) ∪ hole (F.target e)) :=
    fun e => hClear e.val (active e)
  change finiteRegionCharge P (((cell v).finsetCells \ hole v) \ Finset.univ.biUnion cross) = 0 at hZero
  change FiniteRegionTiling P (((cell v).finsetCells \ hole v) \ Finset.univ.biUnion cross)
  rw [← hRegions, F.residual_eq hDis (old v) (H v) v] at hZero ⊢
  have hOrder₀ : (cell v).lower 0 ≤ (cell v).upper 0 := by
    have h := hRoom v 0
    have hn : (0 : ℤ) ≤ room := Int.natCast_nonneg _
    omega
  have hPrism := BoundedHoleSchedule.prismCells_eq (cell v) hOrder₀
  rw [← hPrism] at hZero ⊢
  have hRoom₀ (j : Fin 3) : (room₀ : ℤ) ≤ (cell v).upper j - (cell v).lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hRoom v j)
  apply fill (BoundedHoleSchedule.footprint (cell v)) (F.allIndices (old v) v) (F.allBox (H v) v)
    ((cell v).lower 0) (BoundedHoleSchedule.depth (cell v)) (fun j => hRoom₀ j.succ)
  · have hd := BoundedHoleSchedule.depth_cast (cell v) hOrder₀
    have hr := hRoom₀ 0
    omega
  · exact (F.all_count_le_incident_mul (old v) v).trans (Nat.add_le_add (hCount v) (Nat.mul_le_mul_right k hLoc))
  · exact F.all_physical_geometry minimum oldBound margin separation hMin hMinA
      (le_max_left _ _) (le_max_right _ _) (old v) (H v) v hOrder₀ (hNested v) (hThickness v)
      (hBoundary v) (hOldSep v) hOuter (fun e he => F.avoids_incident_holes hole hAvoid e v he)
  · exact hZero

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveRoutedChart_of_localDegree_three_p2mProof_588d121a0341 := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveRoutedChart_of_localDegree_three_p2mProof_588d121a0341
