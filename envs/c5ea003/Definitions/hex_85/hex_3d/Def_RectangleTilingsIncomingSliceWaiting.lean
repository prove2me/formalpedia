-- Prove2me | Definitions.hex_85.hex_3d.Def_RectangleTilingsIncomingSliceWaiting
-- name    : RectangleTilingsIncomingSliceWaiting
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:09:12.686046+00:00
-- url     : https://prove2.me/theorems/853d8107-8184-5917-accb-36531eee3985
-- title:
--   RectangleTilingsIncomingSliceWaiting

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
import Definitions.hex_dd.hex_0a.Def_RectangleTilingsReflectedActualUniformEventInputs
import Definitions.hex_04.hex_52.Def_RectangleTilingsOutgoingSliceWaiting
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A true positive incoming stage supplies the seed for a periodic
wait on its lower side.  Both boundary heights are individual; the
only width requirement is the literal strict positivity needed for the
first lattice slice to see every incoming carrier and no outgoing one.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage

theorem incomingSlice_positive
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {base : Finset (Site 3)} {input output : ArrayBoundary P movie scale}
    {reserve : Finset (Site 4)} {start : ℤ} {height : ℕ}
    (H : PositiveArrayStage base input output reserve start height)
    (hHeight : 0 < height)
    (hInput : ∀ p ∈ input.carriers, 0 < input.height p)
    (hOutput : ∀ p ∈ output.carriers, 0 < output.height p)
    (physical : Finset (Site 3)) (hReserve : projectedRegionSlice movie start reserve = physical) :
    physical ⊆ base ∧ input.footprintSupport ⊆ base \ physical ∧
      FiniteRegionTiling (deleteAxisPalette P movie) (base \ (physical ∪ input.footprintSupport)) := by
  have HR := H.reflect 0
  have hI : ∀ p ∈ (output.reflectHeight height).carriers, (output.reflectHeight height).height p < height := by
    intro p hp
    exact Nat.sub_lt hHeight (hOutput p hp)
  have hO : ∀ p ∈ (input.reflectHeight height).carriers, (input.reflectHeight height).height p < height := by
    intro p hp
    exact Nat.sub_lt (by omega) (hInput p hp)
  have hs : projectedRegionSlice movie (0 - (start + (height : ℤ)) + (height : ℤ) - 1)
      (reflectRegion movie 0 reserve) = physical := by
    rw [projectedRegionSlice_reflect_movie]
    have he : 0 - 1 - (0 - (start + (height : ℤ)) + (height : ℤ) - 1) = start := by ring
    rw [he]
    exact hReserve
  exact HR.outgoingSlice_positive hHeight hI hO physical hs

end ContinuousRectangleTilings.ProjectedArray.PositiveArrayStage


