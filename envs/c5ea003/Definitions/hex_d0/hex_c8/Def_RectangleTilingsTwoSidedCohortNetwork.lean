-- Prove2me | Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
-- name    : RectangleTilingsTwoSidedCohortNetwork
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:57:00.759904+00:00
-- url     : https://prove2.me/theorems/d0c88e17-df4b-5768-82fe-17eee863cd41
-- title:
--   RectangleTilingsTwoSidedCohortNetwork

import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_22.hex_c7.Def_RectangleTilingsCohortLayoutFamily
import Definitions.hex_06.hex_0d.Def_RectangleTilingsTwoSidedPhysicalTransverse
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_17.hex_08.Def_RectangleTilingsNativeMixedCombRegistry
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_57.hex_cc.Def_RectangleTilingsReindexRegularCharts
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling

/-! The actual native and array rooms are preserved in the common cohort layout. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open PrivateCohortComb RectilinearNetworkSkeleton

variable {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

def slotCohortCut (t : Slot S level len start top) : Cut S level len start top :=
  ⟨height level len t.val, Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩⟩

abbrev CohortSize (z : Cut S level len start top) := (groups S level len start top z).card

abbrev CohortRooms := Σ z : Cut S level len start top, Room (CohortSize S level len start top z)
abbrev CohortLinks := Σ z : Cut S level len start top, Link (CohortSize S level len start top z)

variable (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
  (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
    ↥(cohortCombMembers S level len start top z))
  (side : Slot S level len start top → Bool)

def cohortNativeIndex (t : Slot S level len start top) :
    Fin (CohortSize S level len start top (slotCohortCut S level len start top t) + 1) :=
  (order _).symm ⟨.inl t, (inl_mem_cohortCombMembers S level len start top).mpr rfl⟩

def cohortOutputIndex (z : Cut S level len start top) :
    Fin (CohortSize S level len start top z + 1) :=
  (order z).symm ⟨.inr z, (inr_mem_cohortCombMembers S level len start top).mpr rfl⟩

def cohortNativeRoom (t : Slot S level len start top) : CohortRooms S level len start top :=
  ⟨slotCohortCut S level len start top t, terminal (cohortNativeIndex S level len start top order t)⟩

def cohortOutputRoom (z : Cut S level len start top) : CohortRooms S level len start top :=
  ⟨z, terminal (cohortOutputIndex S level len start top order z)⟩

def twoSidedCohortLayout (T : ℕ) (hT : 0 < T) (z : Cut S level len start top) :
    ProtectedNetworkLayout (Room (CohortSize S level len start top z))
      (Link (CohortSize S level len start top z)) (T : ℤ) :=
  (W z).physicalTransverse T hT cohortRoutingAxes (fun j => (order z j).val.elim side (fun _ => false))

theorem twoSidedCohortLayout_arena (T : ℕ) (hT : 0 < T) (z : Cut S level len start top) :
    (twoSidedCohortLayout S level len start top W order side T hT z).arena =
      reindexRegion cohortRoutingAxes.symm ((W z).physical T hT).arena := by
  unfold twoSidedCohortLayout TwoSidedCohortComb.physicalTransverse
  rw [ProtectedNetworkLayout.reindex_arena, TwoSidedCohortComb.physicalWithEntrances_arena]



theorem twoSidedCohortLayout_pairwise (T : ℕ) (hT : 0 < T)
    (hDisjoint : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena) :
    Pairwise fun z u => Disjoint (twoSidedCohortLayout S level len start top W order side T hT z).arena
      (twoSidedCohortLayout S level len start top W order side T hT u).arena := by
  intro z u h
  rw [twoSidedCohortLayout_arena, twoSidedCohortLayout_arena]
  exact disjoint_reindexRegion cohortRoutingAxes.symm (hDisjoint h)

def commonTwoSidedCohortLayout (T : ℕ) (hT : 0 < T)
    (hDisjoint : Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena) :
    ProtectedNetworkLayout (CohortRooms S level len start top) (CohortLinks S level len start top) (T : ℤ) :=
  ProtectedNetworkLayout.sigmaFamily (twoSidedCohortLayout S level len start top W order side T hT)
    (twoSidedCohortLayout_pairwise S level len start top W order side T hT hDisjoint)

variable {S level len start top W order side}
  {q : Slot S level len start top → Site 3} {array : Cut S level len start top → Site 3}
  (hRead : ∀ z j, (W z).roomSite (terminal j) =
    reindexSite cohortRoutingAxes ((order z j).val.elim q array))

include hRead







end ContinuousRectangleTilings.LiteralCohortTags


