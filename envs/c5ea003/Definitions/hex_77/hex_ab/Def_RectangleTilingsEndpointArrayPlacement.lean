-- Prove2me | Definitions.hex_77.hex_ab.Def_RectangleTilingsEndpointArrayPlacement
-- name    : RectangleTilingsEndpointArrayPlacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:22:24.414121+00:00
-- url     : https://prove2.me/theorems/77ab8705-b842-5cc8-bb14-e184011a43d4
-- title:
--   RectangleTilingsEndpointArrayPlacement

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
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Assemble and retain the actual endpoint room of every emitted source array. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

structure EndpointArrayPlacement {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {M : ℕ+} {events : ℕ} (room : MovieEndpointTag M events → HalfOpenLatticeBox 3)
    (reverse : Bool) (gap : ℕ) (A : ArrayBoundary P movie scale) where
  tag : ArrayCarrier P → MovieEndpointTag M events
  side : ∀ p ∈ A.carriers, (tag p).2.1 = reverse
  residue : ∀ p ∈ A.carriers, (tag p).2.2.val = A.height p % (M : ℕ)
  nested : ∀ p ∈ A.carriers, (arrayFootprint movie (A.atom p) scale).IsNestedIn (room (tag p))
  sameRoomSeparated : (A.carriers : Set (ArrayCarrier P)).Pairwise fun p q => tag p = tag q →
    (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ)

namespace EndpointArrayPlacement

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
  {M : ℕ+} {events : ℕ} {room : MovieEndpointTag M events → HalfOpenLatticeBox 3}
  {reverse : Bool} {gap : ℕ} {A B : ArrayBoundary P movie scale}

def transfer (X : EndpointArrayPlacement room reverse gap A) (h : A.PhaseMatched M B) :
    EndpointArrayPlacement room reverse gap B where
  tag := X.tag
  side := fun p hp => X.side p (h.1.symm ▸ hp)
  residue := fun p hp => (X.residue p (h.1.symm ▸ hp)).trans (h.2 p (h.1.symm ▸ hp))
  nested := fun p hp => X.nested p (h.1.symm ▸ hp)
  sameRoomSeparated := fun _ hp _ hq hn he => X.sameRoomSeparated (h.1.symm ▸ hp) (h.1.symm ▸ hq) hn he

end EndpointArrayPlacement

namespace PrefixArrayHistory

variable {P : Finset (Box 4)} {movie : Fin 4} {scale n : ℕ}
  {initial : ArrayBoundary P movie scale} {born : Fin n → ArrayBoundary P movie scale}
  {M : ℕ+} {events : ℕ} {room : MovieEndpointTag M events → HalfOpenLatticeBox 3}
  {reverse : Bool} {gap : ℕ}



end PrefixArrayHistory
end ContinuousRectangleTilings.ProjectedArray


