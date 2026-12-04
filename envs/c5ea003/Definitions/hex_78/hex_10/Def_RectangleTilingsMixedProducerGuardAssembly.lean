-- Prove2me | Definitions.hex_78.hex_10.Def_RectangleTilingsMixedProducerGuardAssembly
-- name    : RectangleTilingsMixedProducerGuardAssembly
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:22:54.484017+00:00
-- url     : https://prove2.me/theorems/7810ed96-80a6-5dd5-bada-dc64e5abf43c
-- title:
--   RectangleTilingsMixedProducerGuardAssembly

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_78.hex_f1.Def_RectangleTilingsCapLeadTopologyRegistry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! The complete mixed source/registry guard ledger. Native producers,
cap relays, and foreign carriers have distinct literal indices; the
excluded own entry is precisely the true native or final cap host. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes
open scoped Classical

def mixedProducerCarrier {ι κ τ : Type} (foreign : ι → HalfOpenLatticeBox 3)
    (native : κ → HalfOpenLatticeBox 3) (cap : τ → Fin 4 → HalfOpenLatticeBox 3) :
    ι ⊕ (κ ⊕ (τ × Fin 4)) → HalfOpenLatticeBox 3 :=
  Sum.elim foreign (Sum.elim native (fun p => cap p.1 p.2))

def mixedProducerOwn {ι κ τ : Type} : κ ⊕ τ → ι ⊕ (κ ⊕ (τ × Fin 4)) :=
  Sum.elim (fun i => .inr (.inl i)) (fun i => .inr (.inr (i, 3)))

def mixedProducerRegistrySet {ι κ τ : Type} [Fintype κ] [Fintype τ] (J : Finset ι) :
    Finset (ι ⊕ (κ ⊕ (τ × Fin 4))) := J.disjSum Finset.univ

def mixedProducerBoxRegistry {κ τ : Type} (native : κ → HalfOpenLatticeBox 3)
    (cap : τ → Fin 4 → HalfOpenLatticeBox 3) : κ ⊕ τ → Finset (HalfOpenLatticeBox 3) :=
  Sum.elim (fun i => {native i}) (fun i => Finset.univ.image (cap i))







end ContinuousRectangleTilings


