-- Prove2me | Theorems.hex_d4.hex_d3.Thm_ContinuousRectangleTilings_exists_retainedEnclosureAtlas
-- name    : ContinuousRectangleTilings.exists_retainedEnclosureAtlas
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:02:41.768261+00:00
-- url     : https://prove2.me/theorems/d4d3213b-ac43-5cab-835c-c9f09a0db833
-- title:
--   Retaining selected enclosures as cells of an exterior atlas
-- statement:
--   Let $J$ index positive, pairwise separated boxes in a three-dimensional ambient box. Each box has room on two distinct axes, and the endpoint gaps support width $f$. For any $K\subseteq J$, there is an exterior chart deleting exactly the boxes in $J\setminus K$. Every box in $K$ is a single chart cell, and the chart has at most $((2|J|+2)^2)^3+|K|$ cells.
-- source:
--   Lean project Theorems/RectangleTilingsRetainedEnclosureAtlas.lean, lines 25–122.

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
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_b7.hex_a2.Def_RectangleTilingsAtlasEndpointGaps

/-! Keep whole owner cells while the stationary atlas removes long rods. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical

theorem ContinuousRectangleTilings.exists_retainedEnclosureAtlas {ι : Type} (B : HalfOpenLatticeBox 3)
    (J K : Finset ι) (E : ι → HalfOpenLatticeBox 3) (fat : ℕ)
    (hKeep : K ⊆ J) (hB : ∀ j, B.lower j < B.upper j)
    (hGaps : EndpointGaps J B E fat)
    (hNest : ∀ p ∈ J, (E p).IsNestedIn B)
    (hPos : ∀ p ∈ J, ∀ j, (E p).lower j < (E p).upper j)
    (hSpan : ∀ p ∈ J, NonspanningTwo B (E p))
    (hPair : (J : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) 1) :
    ∃ A : ExteriorFatChart fat (cohortCommonExterior B (J \ K) E),
      A.count ≤ ((2 * J.card + 2) * (2 * J.card + 2)) ^ 3 + K.card ∧
      ∀ p ∈ K, ∃ v, A.cell v = E p := by sorry
