-- Prove2me | Theorems.hex_5a.hex_27.Thm_ContinuousRectangleTilings_ProjectedArray_RightEdgeStageSource_projected_seed
-- name    : ContinuousRectangleTilings.ProjectedArray.RightEdgeStageSource.projected_seed
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:22:37.162732+00:00
-- url     : https://prove2.me/theorems/5a27eee2-bf30-5a5a-b5b1-60a0de042740
-- title:
--   The projected seed at a right-hand stage boundary
-- statement:
--   For a legal right-edge stage source on a four-dimensional movie, let $F$ be the masked physical slice one time step before its right edge, projected to the three-dimensional base. Then $F$ lies in the base, the output boundary footprints lie in the complement of $F$, and the complement of their union admits a finite tiling by the projected palette.
-- source:
--   Lean project Theorems/RectangleTilingsRightEdgeStageSources.lean, lines 56–126.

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Right-edge seeds are derived from real positive local stage
certificates.  Neither projected positivity nor a waiting stage is a
constructor hypothesis.  The streamless branch retains original birth
atoms and previously stored stationary array columns.
-/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray
end ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray

open scoped Classical





section
namespace ContinuousRectangleTilings.ProjectedArray.RightEdgeStageSource
end ContinuousRectangleTilings.ProjectedArray.RightEdgeStageSource
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings.ProjectedArray.RightEdgeStageSource

theorem ContinuousRectangleTilings.ProjectedArray.RightEdgeStageSource.projected_seed {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {M : ℕ+} {base : Finset (Site 3)} {world : Finset (Site 4)}
    {output : ArrayBoundary P movie scale} {edge : ℤ}
    (H : RightEdgeStageSource M base world output edge) :
    let physical := maskedMovieSlice movie (edge - 1) world base
    physical ⊆ base ∧ output.footprintSupport ⊆ base \ physical ∧
      FiniteRegionTiling (deleteAxisPalette P movie) (base \ (physical ∪ output.footprintSupport)) := by sorry
