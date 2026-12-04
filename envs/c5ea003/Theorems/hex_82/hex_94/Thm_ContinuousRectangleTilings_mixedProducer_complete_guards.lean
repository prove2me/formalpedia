-- Prove2me | Theorems.hex_82.hex_94.Thm_ContinuousRectangleTilings_mixedProducer_complete_guards
-- name    : ContinuousRectangleTilings.mixedProducer_complete_guards
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:48:58.811571+00:00
-- url     : https://prove2.me/theorems/8294491d-2a35-544b-abfd-b89972a74749
-- title:
--   Combining the native and cap producer clearance records
-- statement:
--   Given the native and cap producer seeds, their owned boxes and foreign reservations with the specified componentwise gaps, the theorem certifies the full mixed registry. Distinct seeds and distinct producers clear one another, and each seed clears every registry item except its designated own box.
-- source:
--   Lean project Theorems/RectangleTilingsMixedProducerGuardAssembly.lean, lines 60–144. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Definitions.hex_78.hex_10.Def_RectangleTilingsMixedProducerGuardAssembly
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! The complete mixed source/registry guard ledger. Native producers,
cap relays, and foreign carriers have distinct literal indices; the
excluded own entry is precisely the true native or final cap host. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open TerminalEscapes
open scoped Classical

theorem ContinuousRectangleTilings.mixedProducer_complete_guards {ι κ τ : Type} [Fintype κ] [Fintype τ]
    (J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
    (native nativeSeed : κ → HalfOpenLatticeBox 3)
    (capSeed : τ → HalfOpenLatticeBox 3) (capCell : τ → Fin 4 → HalfOpenLatticeBox 3) (guard : ℤ)
    (hNativeSeedPair : Pairwise fun i j => (nativeSeed i).SeparatedBy (nativeSeed j) guard)
    (hNativePair : Pairwise fun i j => (native i).SeparatedBy (native j) guard)
    (hNativeOwn : ∀ i j, j ≠ i → (nativeSeed i).SeparatedBy (native j) guard)
    (hNativeForeign : ∀ i r, r ∈ J → (nativeSeed i).SeparatedBy (foreign r) guard)
    (hCapSeedPair : Pairwise fun i j => (capSeed i).SeparatedBy (capSeed j) guard)
    (hCapPair : ∀ i j, i ≠ j → ∀ v w, (capCell i v).SeparatedBy (capCell j w) guard)
    (hCapOther : ∀ i j, i ≠ j → ∀ v, (capSeed i).SeparatedBy (capCell j v) guard)
    (hCapOwn : ∀ i v, v ≠ 3 → (capSeed i).SeparatedBy (capCell i v) guard)
    (hCapForeign : ∀ i r, r ∈ J → (capSeed i).SeparatedBy (foreign r) guard)
    (hMixed : ∀ i j,
      (nativeSeed i).SeparatedBy (capSeed j) guard ∧
      (∀ v, (nativeSeed i).SeparatedBy (capCell j v) guard) ∧
      (capSeed j).SeparatedBy (native i) guard ∧
      (∀ v, (native i).SeparatedBy (capCell j v) guard)) :
    let seed := Sum.elim nativeSeed capSeed
    let carrier := mixedProducerCarrier foreign native capCell
    let own := mixedProducerOwn (ι := ι) (κ := κ) (τ := τ)
    (Pairwise fun i j => (seed i).SeparatedBy (seed j) guard) ∧
    (∀ i r, r ∈ mixedProducerRegistrySet (κ := κ) (τ := τ) J → r ≠ own i →
      (seed i).SeparatedBy (carrier r) guard) ∧
    (∀ i j, i ≠ j → ∀ Q ∈ mixedProducerBoxRegistry native capCell i,
      ∀ U ∈ mixedProducerBoxRegistry native capCell j, Q.SeparatedBy U guard) := by sorry
