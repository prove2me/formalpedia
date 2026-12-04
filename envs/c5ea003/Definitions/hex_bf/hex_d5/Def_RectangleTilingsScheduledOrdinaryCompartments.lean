-- Prove2me | Definitions.hex_bf.hex_d5.Def_RectangleTilingsScheduledOrdinaryCompartments
-- name    : RectangleTilingsScheduledOrdinaryCompartments
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:03:04.088372+00:00
-- url     : https://prove2.me/theorems/bfd5c351-13e3-5fe4-855f-69251689ce3f
-- title:
--   RectangleTilingsScheduledOrdinaryCompartments

import Mathlib.Logic.Equiv.Fin.Basic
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
import Definitions.hex_23.hex_e2.Def_RectangleTilingsScheduledOrdinaryCutPadding
import Definitions.hex_b1.hex_d4.Def_RectangleTilingsActualEventCountBudget
import Definitions.hex_05.hex_50.Def_RectangleTilingsProtectedLeadPlacement
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_17.hex_08.Def_RectangleTilingsNativeMixedCombRegistry
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags

/-! Allocate one protected shelf for all array rooms in a scheduled ordinary event. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

theorem scheduled_ordinary_compartment_budgets
    {ι σ : Type} [Fintype σ] (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start finish : ℤ)
    (maxPorts stationaryBound rawWidth stationaryWidth : ℕ)
    (hS : S.card ≤ maxPorts) (hStationary : Fintype.card σ ≤ stationaryBound) :
    Fintype.card (Cut S level len start finish) ≤ 2 * maxPorts ∧
      (Fintype.card ↥S + Fintype.card σ) * max rawWidth stationaryWidth +
        Fintype.card (Slot S level len start finish) ≤
        (maxPorts + stationaryBound) * max rawWidth stationaryWidth + 2 * maxPorts := by
  obtain ⟨_, _, hSlot, hCut⟩ := cohort_room_link_budgets S level len start finish maxPorts hS
  have hN : Fintype.card ↥S + Fintype.card σ ≤ maxPorts + stationaryBound := by
    simpa only [Fintype.card_coe] using Nat.add_le_add hS hStationary
  exact ⟨hCut, Nat.add_le_add (Nat.mul_le_mul_right _ hN) hSlot⟩



end ContinuousRectangleTilings.LiteralCohortTags


