-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_retainedEnclosureAtlas
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:03:22.102688+00:00
-- url     : https://prove2.me/submissions/2c76698e-24bc-4431-afab-cd1850ec98cc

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_21.hex_fb.Def_RectangleTilingsPeriodicRodExterior
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_b7.hex_a2.Def_RectangleTilingsAtlasEndpointGaps
import Theorems.hex_c9.hex_7b.Thm_ContinuousRectangleTilings_ExteriorFatChart_attach_preserving

/-! Actual coarse-grid neighbors at a free enclosure face. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings







theorem ExteriorFatChart.enclosure_face_grid_neighbor {coarse : ℤ} {U : Finset (Site 3)}
    (A : ExteriorFatChart coarse U) (levels : Fin 3 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell levels)
    (E : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hEndpoints : ∀ j, E.lower j ∈ levels j ∧ E.upper j ∈ levels j)
    (hPos : ∀ j, E.lower j < E.upper j)
    (hSite : enclosureFaceNeighborSite E axis reflected ∈ U) :
    ∃ v, (if reflected then E.lower axis = (A.cell v).upper axis
      else E.upper axis = (A.cell v).lower axis) ∧
      ∀ j ≠ axis, coarse ≤ min (E.upper j) ((A.cell v).upper j) - max (E.lower j) ((A.cell v).lower j) := by
  classical
  rw [← A.cover] at hSite
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hSite
  have hu := ((A.cell v).mem_finsetCells_iff _).mp hv
  refine ⟨v, ?_, ?_⟩
  · cases reflected
    · have h := hu axis
      simp only [enclosureFaceNeighborSite, Function.update_self, Bool.false_eq_true, if_false] at h
      change (A.cell v).lower axis ≤ E.upper axis ∧ E.upper axis < (A.cell v).upper axis at h
      have hl := (hGrid v).level_outside (hEndpoints axis).2
      simp only [Bool.false_eq_true, if_false]
      omega
    · have h := hu axis
      simp only [enclosureFaceNeighborSite, Function.update_self, if_true] at h
      change (A.cell v).lower axis ≤ E.lower axis - 1 ∧ E.lower axis - 1 < (A.cell v).upper axis at h
      have hl := (hGrid v).level_outside (hEndpoints axis).1
      simp only [if_true]
      omega
  · intro j hj
    have h := hu j
    simp only [enclosureFaceNeighborSite, Function.update_of_ne hj] at h
    have hlo := (hGrid v).level_outside (hEndpoints j).1
    have hhi := (hGrid v).level_outside (hEndpoints j).2
    have hlEq : (A.cell v).lower j = E.lower j := by omega
    have huLe : (A.cell v).upper j ≤ E.upper j := by have hp := hPos j; omega
    rw [min_eq_right huLe, hlEq, max_self]
    simpa only [hlEq] using A.width v j



end ContinuousRectangleTilings

end

/-!
# Positive exteriors from actual common-phase endpoint geometry

The cut list is constructed from the literal boxes. Its cardinality is
bounded by the obstacle count; its fat spacing follows from the actual
common endpoint phase. No spacing assertion is inferred from disjointness.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedRodExterior



theorem endpointLevels_card {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (R : ι → HalfOpenLatticeBox 3) (j : Fin 3) : (endpointLevels I B R j).card ≤ 2 * I.card + 2 := by
  classical
  have h0 := Finset.card_insert_le (B.lower j)
    (insert (B.upper j) ((I.image (fun i => (R i).lower j)) ∪ I.image (fun i => (R i).upper j)))
  have h1 := Finset.card_insert_le (B.upper j) ((I.image (fun i => (R i).lower j)) ∪ I.image (fun i => (R i).upper j))
  have h2 := Finset.card_union_le (I.image (fun i => (R i).lower j)) (I.image (fun i => (R i).upper j))
  have h3 : (I.image (fun i => (R i).lower j)).card ≤ I.card := Finset.card_image_le
  have h4 : (I.image (fun i => (R i).upper j)).card ≤ I.card := Finset.card_image_le
  change (insert (B.lower j) (insert (B.upper j) ((I.image (fun i => (R i).lower j)) ∪ I.image (fun i => (R i).upper j)))).card ≤ _
  omega





end ContinuousRectangleTilings.ProjectedRodExterior

namespace ContinuousRectangleTilings



end ContinuousRectangleTilings

end

/-! Keep whole owner cells while the stationary atlas removes long rods. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical



/-- The omitted shapes are the actual `J \ K` boxes. The retained
enclosures in `K` rejoin as whole cells, regardless of unrelated
coarse cuts crossing their interiors. Each has a free outside face. -/
theorem exists_retainedEnclosureAtlas_p2mProof_0e8feef82bc3 {ι : Type} (B : HalfOpenLatticeBox 3)
    (J K : Finset ι) (E : ι → HalfOpenLatticeBox 3) (fat : ℕ)
    (hKeep : K ⊆ J) (hB : ∀ j, B.lower j < B.upper j)
    (hGaps : EndpointGaps J B E fat)
    (hNest : ∀ p ∈ J, (E p).IsNestedIn B)
    (hPos : ∀ p ∈ J, ∀ j, (E p).lower j < (E p).upper j)
    (hSpan : ∀ p ∈ J, NonspanningTwo B (E p))
    (hPair : (J : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) 1) :
    ∃ A : ExteriorFatChart fat (cohortCommonExterior B (J \ K) E),
      A.count ≤ ((2 * J.card + 2) * (2 * J.card + 2)) ^ 3 + K.card ∧
      ∀ p ∈ K, ∃ v, A.cell v = E p := by
  let level := endpointLevels J B E
  have hAmbient (j : Fin 3) : B.lower j ∈ level j ∧ B.upper j ∈ level j := by
    simp [level, endpointLevels]
  have hEndpoints (p : ι) (hp : p ∈ J) (j : Fin 3) :
      (E p).lower j ∈ level j ∧ (E p).upper j ∈ level j := by
    simp only [level, endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨p, hp, rfl⟩))⟩
  have hSite (p : ι) (hp : p ∈ J) : ∃ axis reflected,
      enclosureFaceNeighborSite (E p) axis reflected ∈ cohortCommonExterior B J E := by
    obtain ⟨axis, _, _, hSide, _⟩ := hSpan p hp
    rcases hSide with h | h
    · exact ⟨axis, true, enclosureFaceNeighborSite_mem_exterior B J E p hp (E p) rfl axis true
        (hNest p hp) (hPos p hp) h (fun q hq hn => hPair hp hq hn.symm)⟩
    · exact ⟨axis, false, enclosureFaceNeighborSite_mem_exterior B J E p hp (E p) rfl axis false
        (hNest p hp) (hPos p hp) h (fun q hq hn => hPair hp hq hn.symm)⟩
  have hNonempty : (cohortCommonExterior B J E).Nonempty := by
    by_cases empty : J = ∅
    · refine ⟨B.lower, ?_⟩
      simpa only [cohortCommonExterior, empty, Finset.biUnion_empty, Finset.sdiff_empty] using
        (B.mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hB j⟩)
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨axis, reflected, point⟩ := hSite p hp
      exact ⟨_, point⟩
  obtain ⟨n, cells, root, hn, hCover, hDisj, hWidth, hGrid, hPath⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid level B J E (2 * J.card + 2) fat
      (endpointLevels_card J B E) hAmbient hEndpoints hGaps
      (connected_exterior J B E hNest hPos hSpan hPair) hNonempty
  let coarse : ExteriorFatChart fat (cohortCommonExterior B J E) :=
    ⟨n, cells, root, hCover, hDisj, hWidth, hPath⟩
  let pieces (p : ↥K) := (E p.val).finsetCells
  let patch (p : ↥K) : ExteriorFatChart fat (pieces p) := ExteriorFatChart.of_box (E p.val) fat
    (fun j => hGaps j _ _ (hEndpoints p.val (hKeep p.property) j).1
      (hEndpoints p.val (hKeep p.property) j).2 (hPos p.val (hKeep p.property) j))
  have hAway (p : ↥K) : Disjoint (cohortCommonExterior B J E) (pieces p) := by
    exact Finset.disjoint_left.mpr (fun _ hu hp => (Finset.mem_sdiff.mp hu).2
      (Finset.mem_biUnion.mpr ⟨p.val, hKeep p.property, hp⟩))
  have hDistinct : Pairwise fun p q : ↥K => Disjoint (pieces p) (pieces q) :=
    fun p q hn => (hPair (hKeep p.property) (hKeep q.property) (fun he => hn (Subtype.ext he))).disjoint_finsetCells
      (by norm_num)
  have hJoin (p : ↥K) : ∃ v w, FatRectangularFaceAdjacent fat (coarse.cell v) ((patch p).cell w) := by
    have hp := hKeep p.property
    obtain ⟨axis, reflected, hs⟩ := hSite p.val hp
    obtain ⟨v, hMeet, hTan⟩ := coarse.enclosure_face_grid_neighbor level hGrid (E p.val) axis reflected
      (hEndpoints p.val hp) (hPos p.val hp) hs
    refine ⟨v, (patch p).root, axis, ?_, ?_⟩
    · change (coarse.cell v).upper axis = (E p.val).lower axis ∨
        (E p.val).upper axis = (coarse.cell v).lower axis
      cases reflected
      · exact Or.inr hMeet
      · exact Or.inl hMeet.symm
    · intro j hj
      simpa only [patch, ExteriorFatChart.of_box, min_comm, max_comm] using hTan j hj
  obtain ⟨A, hA, _, hCells⟩ := coarse.attach_preserving pieces patch hAway hDistinct hJoin
  have hExact : cohortCommonExterior B J E ∪ Finset.univ.biUnion pieces =
      cohortCommonExterior B (J \ K) E := by
    ext u
    simp only [cohortCommonExterior, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
      Finset.mem_univ, true_and, pieces]
    constructor
    · rintro (⟨hU, hNo⟩ | ⟨p, hU⟩)
      · exact ⟨hU, fun ⟨p, hp, hu⟩ => hNo ⟨p, hp.1, hu⟩⟩
      · refine ⟨(hNest p.val (hKeep p.property)).finsetCells_subset hU, ?_⟩
        rintro ⟨q, ⟨hq, hNo⟩, hv⟩
        have hn : p.val ≠ q := by
          intro he
          exact hNo (he ▸ p.property)
        exact Finset.disjoint_left.mp ((hPair (hKeep p.property) hq hn).disjoint_finsetCells
          (by norm_num)) hU hv
    · rintro ⟨hU, hNo⟩
      by_cases ha : ∃ p ∈ J, u ∈ (E p).finsetCells
      · obtain ⟨p, hp, hu⟩ := ha
        have hk : p ∈ K := by
          by_contra h
          exact hNo ⟨p, ⟨hp, h⟩, hu⟩
        exact Or.inr ⟨⟨p, hk⟩, hu⟩
      · exact Or.inl ⟨hU, ha⟩
  have hFinal : ∃ A' : ExteriorFatChart fat (cohortCommonExterior B J E ∪ Finset.univ.biUnion pieces),
      A'.count ≤ ((2 * J.card + 2) * (2 * J.card + 2)) ^ 3 + K.card ∧
      ∀ p ∈ K, ∃ v, A'.cell v = E p := by
    refine ⟨A, ?_, fun p hp => hCells ⟨p, hp⟩ (patch ⟨p, hp⟩).root⟩
    rw [hA]
    change n + (∑ _ : ↥K, (1 : ℕ)) ≤ _
    simpa using Nat.add_le_add_right hn K.card
  exact hExact ▸ hFinal

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_retainedEnclosureAtlas_p2mProof_0e8feef82bc3 := @ContinuousRectangleTilings.exists_retainedEnclosureAtlas_p2mProof_0e8feef82bc3
