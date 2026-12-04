-- Prove2me | Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
-- name    : RectangleTilingsCoarseCombCutReadback
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:48:12.204403+00:00
-- url     : https://prove2.me/theorems/2acc4cba-9c2d-5cc6-9216-e01162017059
-- title:
--   RectangleTilingsCoarseCombCutReadback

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
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual endpoints of the wide regular comb lie on the shared coarse atlas. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

private theorem gridPitch_endpoint_dvd (T : ℕ) (p k : ℤ) :
    (T : ℤ) ∣ p * gridPitch T + k * (T : ℤ) := by
  refine ⟨4 * p + k, ?_⟩
  unfold gridPitch
  ring

theorem placedGridRoom_meshEndpoints (T : ℕ) (p : Site 3) (j : Fin 3) :
    (T : ℤ) ∣ (placedGridRoom T p).lower j ∧ (T : ℤ) ∣ (placedGridRoom T p).upper j := by
  exact ⟨by simpa only [placedGridRoom, zero_mul, add_zero] using gridPitch_endpoint_dvd T (p j) 0,
    gridPitch_endpoint_dvd T (p j) 3⟩

theorem placedGridCore_meshEndpoints (T : ℕ) (p : Site 3) (j : Fin 3) :
    (T : ℤ) ∣ (placedGridCore T p).lower j ∧ (T : ℤ) ∣ (placedGridCore T p).upper j := by
  exact ⟨by simpa only [placedGridCore, one_mul] using gridPitch_endpoint_dvd T (p j) 1,
    gridPitch_endpoint_dvd T (p j) 2⟩

theorem RectilinearNetworkSkeleton.placedLink_meshEndpoints {V E : Type}
    (K : RectilinearNetworkSkeleton V E) (T : ℕ) (e : E) (j : Fin 3) :
    ((T : ℤ) ∣ (K.placedLink T e).lower j ∧ (T : ℤ) ∣ (K.placedLink T e).upper j) ∧
    ((T : ℤ) ∣ (K.placedLinkCore T e).lower j ∧ (T : ℤ) ∣ (K.placedLinkCore T e).upper j) := by
  by_cases hj : j = K.axis e
  · subst j
    simp only [placedLink, placedLinkCore, HalfOpenLatticeBox.axisSlab, Function.update_self]
    exact ⟨⟨(placedGridRoom_meshEndpoints T _ _).2, (placedGridRoom_meshEndpoints T _ _).1⟩,
      (placedGridRoom_meshEndpoints T _ _).2, (placedGridRoom_meshEndpoints T _ _).1⟩
  · simp only [placedLink, placedLinkCore, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
    exact ⟨placedGridRoom_meshEndpoints T _ _, placedGridCore_meshEndpoints T _ _⟩



end ContinuousRectangleTilings


