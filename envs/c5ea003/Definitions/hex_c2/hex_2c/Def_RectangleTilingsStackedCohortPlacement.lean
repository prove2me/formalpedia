-- Prove2me | Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
-- name    : RectangleTilingsStackedCohortPlacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:51:14.445481+00:00
-- url     : https://prove2.me/theorems/c22c7bf0-a471-552e-b93c-dc09e51f5054
-- title:
--   RectangleTilingsStackedCohortPlacement

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_40.hex_b0.Def_RectangleTilingsCohortPhysicalPlacement
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Private terminal columns for bounded vertically stacked F/G neighborhoods. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton
open ProjectedArray

/-- The mesh labels whose cells meet a physical box in the specified
coordinate. We enumerate the literal interval, including negative sites. -/
def blockedCohortMeshLabels {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (T : ℕ) (axis : Fin 3) : Finset ℤ :=
  S.biUnion fun t => (Finset.Ico ((B t).lower axis) ((B t).upper axis)).image (· / gridPitch T)









namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)



end PrivateCohortComb





/-- The numerical certificate for a selected native F or G exit. -/
structure StackedPhysicalExit (T minSpan extra : ℕ) (physical : HalfOpenLatticeBox 3)
    (f L : Fin 3 → ℕ) (reverse : Fin 3 → Bool) (axis : Fin 3) where
  offset : Fin 3 → ℕ
  site : Site 3
  span : ℕ
  span_min : minSpan ≤ span
  span_max : span + 3 * T ≤ extra
  transverse : ∀ j ≠ axis, offset j + 3 * T ≤ f j
  profile : CorridorRoomProfile
    (openCornerGridExitLink (openCornerAnchor physical reverse) reverse axis (openCornerReach f L axis)
      offset (3 * T) span)
    (openCornerGridExitLink (openCornerAnchor physical reverse) reverse axis (openCornerReach f L axis)
      (openCornerExitOffset offset T) T span)
    (placedGridRoom T site) (placedGridCore T site) axis (reverse axis)



namespace StackedPhysicalExit

variable {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {reverse : Fin 3 → Bool} {axis : Fin 3}

def outerLink (E : StackedPhysicalExit T minSpan extra F f L reverse axis) : HalfOpenLatticeBox 3 :=
  openCornerGridExitLink (openCornerAnchor F reverse) reverse axis (openCornerReach f L axis)
    E.offset (3 * T) E.span

















end StackedPhysicalExit











end ContinuousRectangleTilings


