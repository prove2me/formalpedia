-- Prove2me | Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
-- name    : RectangleTilingsNativeTrackCuts
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:35:06.521637+00:00
-- url     : https://prove2.me/theorems/ff6c92d9-ac0f-5f27-88e6-7ada32cd5085
-- title:
--   RectangleTilingsNativeTrackCuts

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior

/-! Native levels and mesh levels remain separated inside one exceptional chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

 def nativeCuts (lo hi : Site 3) (f L : Fin 3 → ℕ) (j : Fin 3) : Finset ℤ :=
  {lo j, 0, (f j : ℤ), (L j : ℤ), hi j} ∪
    if j = 1 then {(L j : ℤ) + f j} else ∅

/-- The original F/G cuts remain available when an arm sleeve is
returned to the exterior chart. -/
def nativeRawPhysicalLevels (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (j : Fin 3) :
    Finset ℤ :=
  ({0, (f j : ℤ), (L j : ℤ), (openCornerReach f L j : ℤ)} : Finset ℤ).image (physicalChartCut a s j)





def nativeMeshWindow (hi : Site 3) (f L : Fin 3 → ℕ) (fat : ℕ) (j : Fin 3) (x : ℤ) : Prop :=
  ((fat : ℤ) ≤ x ∧ x + (fat : ℤ) ≤ f j) ∨
    ((openCornerReach f L j : ℤ) + (fat : ℤ) ≤ x ∧ x + (fat : ℤ) ≤ hi j)

 def pullPlane (a : Site 3) (s : Fin 3 → Bool) (j : Fin 3) (x : ℤ) : ℤ :=
  if s j then a j - x else x - a j









namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T pad minSpan turnMargin extra F f L s axis cut)



end FixedApertureBentExit













end ContinuousRectangleTilings


