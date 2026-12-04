-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.actualEventArena_geometry
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:42:31.596603+00:00
-- url     : https://prove2.me/submissions/1cf58da7-0a02-4636-a3ef-d4799395fbfc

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_0a.hex_fa.Def_RectangleTilingsStartingNativeOwnerNode
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Exact finite grouping of physical endpoint slots in a periodic band. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open scoped BigOperators

variable {ι : Type}









variable (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

















theorem groups_pairwiseDisjoint : Pairwise fun z z' : Cut S level len start top =>
    Disjoint (groups S level len start top z) (groups S level len start top z') := by
  intro z z' h
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  exact h (Subtype.ext (((mem_groups S level len start top).mp ht).symm.trans
    ((mem_groups S level len start top).mp ht')))





















end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Exact disjointness and ambient containment of the completed event arenas. -/
set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

private theorem disjoint_finset_of_separated_boxes {A B : HalfOpenLatticeBox 3}
    (h : A.SeparatedBy B 1) : Disjoint A.finsetCells B.finsetCells :=
  h.disjoint_finsetCells (by norm_num)

private theorem biUnion_split_pair {J : Type} {I : Finset J}
    (f g : J → Finset (Site 3)) :
    (I.biUnion fun t => f t ∪ g t) = I.biUnion f ∪ I.biUnion g := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨t, ht, h | h⟩
    · exact Or.inl ⟨t, ht, h⟩
    · exact Or.inr ⟨t, ht, h⟩
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact ⟨t, ht, Or.inl h⟩
    · exact ⟨t, ht, Or.inr h⟩

/-- The ordinary pieces keep the literal slot table, and a direct
collar keeps its actual owning source. Geometry between different
owners follows from their prepared guard boxes. -/
theorem actualEventArena_geometry_p2mProof_f56f6c4f18d5 {ι U : Type} [Fintype U]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (R : ↥S → HalfOpenLatticeBox 3)
    (input path : Slot S level len start top → Finset (Site 3))
    (late : Cut S level len start top → Finset (Site 3))
    (direct : U → Finset (Site 3)) (directOwner : U → ↥S)
    (parked : ↥S → Finset (Site 3)) (stationary : Finset (Site 3))
    (hOwnerApart : Pairwise fun v w => (R v).SeparatedBy (R w) 1)
    (hR : ∀ v, (R v).IsNestedIn B)
    (hSlot : ∀ t, input t ∪ path t ⊆ (R (eventOwner S level len start top t)).finsetCells)
    (hDirect : ∀ u, direct u ⊆ (R (directOwner u)).finsetCells)
    (hPark : ∀ v, parked v ⊆ (R v).finsetCells)
    (hRStat : ∀ v, Disjoint (R v).finsetCells stationary)
    (hSlotLocal : ∀ t u, t ≠ u → eventOwner S level len start top t = eventOwner S level len start top u →
      Disjoint (input t ∪ path t) (input u ∪ path u))
    (hDirectOwner : Function.Injective directOwner)
    (hDirectSlot : ∀ u t, directOwner u = eventOwner S level len start top t →
      Disjoint (direct u) (input t ∪ path t))
    (hSlotPark : ∀ t, Disjoint (input t ∪ path t) (parked (eventOwner S level len start top t)))
    (hDirectPark : ∀ u, Disjoint (direct u) (parked (directOwner u)))
    (hInputPath : ∀ t, Disjoint (input t) (path t))
    (hLate : ∀ z, late z ⊆ B.finsetCells \ stationary)
    (hLateOwner : ∀ z v, Disjoint (late z) (R v).finsetCells)
    (hLateApart : Pairwise fun z w => Disjoint (late z) (late w)) :
    let core (z : Cut S level len start top) := ((groups S level len start top z).biUnion path) ∪ late z
    let arena (z : Cut S level len start top) := ((groups S level len start top z).biUnion input) ∪ core z
    let pieces : Cut S level len start top ⊕ U → Finset (Site 3) := Sum.elim arena direct
    let available := B.finsetCells \ ((Finset.univ.biUnion parked) ∪ stationary)
    (∀ z, Disjoint ((groups S level len start top z).biUnion input) (core z)) ∧
      (∀ t, pieces t ⊆ available) ∧ Pairwise (fun a b => Disjoint (pieces a) (pieces b)) := by
  classical
  intro core arena pieces available
  let own := eventOwner S level len start top
  let native (z : Cut S level len start top) :=
    (groups S level len start top z).biUnion fun t => input t ∪ path t
  have hArena (z : Cut S level len start top) : arena z = native z ∪ late z := by
    change (groups S level len start top z).biUnion input ∪
      ((groups S level len start top z).biUnion path ∪ late z) = _
    rw [← Finset.union_assoc, ← biUnion_split_pair input path]
  have slotPair : Pairwise fun t u => Disjoint (input t ∪ path t) (input u ∪ path u) := by
    intro t u hne
    by_cases he : own t = own u
    · exact hSlotLocal t u hne he
    · exact (disjoint_finset_of_separated_boxes (hOwnerApart he)).mono (hSlot t) (hSlot u)
  have directSlot (u : U) (t : Slot S level len start top) : Disjoint (direct u) (input t ∪ path t) := by
    by_cases he : directOwner u = own t
    · exact hDirectSlot u t he
    · exact (disjoint_finset_of_separated_boxes (hOwnerApart he)).mono (hDirect u) (hSlot t)
  have localAvailable (X : Finset (Site 3)) (v : ↥S)
      (hX : X ⊆ (R v).finsetCells) (hOwn : Disjoint X (parked v)) : X ⊆ available := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨(hR v).finsetCells_subset (hX hx), ?_⟩
    intro h
    rcases Finset.mem_union.mp h with hp | hs
    · obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hp
      by_cases he : v = w
      · subst w
        exact Finset.disjoint_left.mp hOwn hx hw
      · exact Finset.disjoint_left.mp (disjoint_finset_of_separated_boxes (hOwnerApart he)) (hX hx) (hPark w hw)
    · exact Finset.disjoint_left.mp (hRStat v) (hX hx) hs
  have lateAvailable (z : Cut S level len start top) : late z ⊆ available := by
    intro x hx
    obtain ⟨hB, hS⟩ := Finset.mem_sdiff.mp (hLate z hx)
    refine Finset.mem_sdiff.mpr ⟨hB, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp (hLateOwner z v) hx (hPark v hv)
    · exact hS h
  have lateNative (z w : Cut S level len start top) : Disjoint (late z) (native w) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (hLateOwner z (own t)) hx (hSlot t ht)
  have nativePair : Pairwise fun z w => Disjoint (native z) (native w) := by
    intro z w hne
    apply Finset.disjoint_left.mpr
    intro x hz hw
    obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hw
    have htu : t ≠ u := fun he =>
      Finset.disjoint_left.mp (groups_pairwiseDisjoint S level len start top hne) ht (he.symm ▸ hu)
    exact Finset.disjoint_left.mp (slotPair htu) hxt hxu
  refine ⟨?_, ?_, ?_⟩
  · intro z
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_union.mp hy with hp | hL
    · obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hp
      by_cases h : t = u
      · subst u
        exact Finset.disjoint_left.mp (hInputPath t) hxt hxu
      · exact Finset.disjoint_left.mp (slotPair h) (Finset.mem_union_left _ hxt) (Finset.mem_union_right _ hxu)
    · exact Finset.disjoint_left.mp (hLateOwner z (own t)) hL (hSlot t (Finset.mem_union_left _ hxt))
  · rintro (z | u)
    · change arena z ⊆ available
      rw [hArena]
      exact Finset.union_subset (Finset.biUnion_subset.mpr fun t _ =>
        localAvailable _ (own t) (hSlot t) (hSlotPark t)) (lateAvailable z)
    · exact localAvailable _ (directOwner u) (hDirect u) (hDirectPark u)
  · have directArena (u : U) (z : Cut S level len start top) : Disjoint (direct u) (arena z) := by
      rw [hArena]
      refine Finset.disjoint_union_right.mpr ⟨?_, (hLateOwner z (directOwner u)).symm.mono_left (hDirect u)⟩
      apply Finset.disjoint_left.mpr
      intro x hx hz
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hz
      exact Finset.disjoint_left.mp (directSlot u t) hx ht
    rintro (z | u) (w | v) hn
    · have hne : z ≠ w := fun e => hn (congrArg Sum.inl e)
      change Disjoint (arena z) (arena w)
      rw [hArena z, hArena w]
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨nativePair hne, (lateNative w z).symm⟩,
          Finset.disjoint_union_right.mpr ⟨lateNative z w, hLateApart hne⟩⟩
    · exact (directArena v z).symm
    · exact directArena u w
    · have he : directOwner u ≠ directOwner v := fun e => hn (congrArg Sum.inr (hDirectOwner e))
      exact (disjoint_finset_of_separated_boxes (hOwnerApart he)).mono (hDirect u) (hDirect v)

end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.actualEventArena_geometry_p2mProof_f56f6c4f18d5 := @ContinuousRectangleTilings.LiteralCohortTags.actualEventArena_geometry_p2mProof_f56f6c4f18d5
