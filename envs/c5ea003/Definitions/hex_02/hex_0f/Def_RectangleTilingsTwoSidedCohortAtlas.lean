-- Prove2me | Definitions.hex_02.hex_0f.Def_RectangleTilingsTwoSidedCohortAtlas
-- name    : RectangleTilingsTwoSidedCohortAtlas
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:57:57.061126+00:00
-- url     : https://prove2.me/theorems/020fa778-4bd6-56e6-af5d-9cb5f48e7f31
-- title:
--   RectangleTilingsTwoSidedCohortAtlas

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily

/-! Literal cuts and positive lattice gaps for the regular cohort atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton







namespace LiteralCohortTags

open PrivateCohortComb

variable {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}
  (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
  (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
    ↥(cohortCombMembers S level len start top z))
  (side : Slot S level len start top → Bool)

theorem twoSidedCohortLayout_meshEndpoints (T : ℕ) (hT : 0 < T)
    (z : Cut S level len start top) :
    let L := twoSidedCohortLayout S level len start top W order side T hT z
    (∀ v j, ((T : ℤ) ∣ (L.room v).lower j) ∧ ((T : ℤ) ∣ (L.room v).upper j) ∧
      ((T : ℤ) ∣ (L.roomCore v).lower j) ∧ ((T : ℤ) ∣ (L.roomCore v).upper j)) ∧
    ∀ t j, ((T : ℤ) ∣ (L.corridor t).lower j) ∧ ((T : ℤ) ∣ (L.corridor t).upper j) ∧
      ((T : ℤ) ∣ (L.corridorCore t).lower j) ∧ ((T : ℤ) ∣ (L.corridorCore t).upper j) := by
  intro L
  let e := cohortRoutingAxes.symm
  refine ⟨?_, ?_⟩
  · intro v j
    have hR := placedGridRoom_meshEndpoints T ((W z).roomSite v) (e j)
    have hC := placedGridCore_meshEndpoints T ((W z).roomSite v) (e j)
    exact ⟨hR.1, hR.2, hC.1, hC.2⟩
  · intro t j
    have h := (W z).skeleton.placedLink_meshEndpoints T t (e j)
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩











end LiteralCohortTags

end ContinuousRectangleTilings


