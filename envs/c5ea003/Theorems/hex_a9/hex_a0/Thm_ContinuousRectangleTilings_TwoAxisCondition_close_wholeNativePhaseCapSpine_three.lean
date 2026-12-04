-- Prove2me | Theorems.hex_a9.hex_a0.Thm_ContinuousRectangleTilings_TwoAxisCondition_close_wholeNativePhaseCapSpine_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.close_wholeNativePhaseCapSpine_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:22:28.132765+00:00
-- url     : https://prove2.me/theorems/a9a0671d-6aa4-5153-ab7f-a8dd6e365c1c
-- title:
--   Positive native phase caps around foreign rods
-- statement:
--   Close a periodic three-dimensional native phase slab while retaining its original native holes and foreign longitudinal rods. The resulting positive tiling covers the union of the cap and middle regions with precisely those two stock families omitted.
-- source:
--   Lean project Theorems/RectangleTilingsWholeNativePhaseCapSpine.lean, lines 15–222. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Keep each native producer and its hole undivided across the phase cuts.
The caps occupy only the cells outside those full native producers. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.close_wholeNativePhaseCapSpine_three {P : Finset (Box 3)}
    {κ σ ν : Type} [Fintype κ] [Fintype σ]
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (A : HalfOpenLatticeBox 3) (lo hi : ℤ)
    (hA : ∀ j, A.lower j ≤ A.upper j) (hLo : A.lower 0 ≤ lo) (hSpan : lo ≤ hi)
    (hHi : hi ≤ A.upper 0) (hPhase : hi ≡ lo [ZMOD (M : ℤ)])
    (S : Finset ν) (W : ν → HalfOpenLatticeBox 3)
    (hW : ∀ i ∈ S, (W i).IsNestedIn (A.axisSlab 0 lo hi))
    (hEnds : ∀ i ∈ S, (W i).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (W i).upper 0 ≡ lo [ZMOD (M : ℤ)])
    (arena foreign ordinary : Finset (Site 3))
    (native old nativeOutput : κ → Finset (Site 3))
    (corner relay capOutput : σ → Finset (Site 3)) :
    let caps := phaseCapCells A 0 lo hi
    let nativeAll := Finset.univ.biUnion native
    let relayAll := Finset.univ.biUnion relay
    let middle := S.biUnion (fun i => (W i).finsetCells)
    let wrapper := caps ∪ middle
    let physical := Finset.univ.biUnion old
    let outputs := Finset.univ.biUnion (Sum.elim nativeOutput capOutput)
    wrapper = caps ∪ (arena ∪ (nativeAll ∪ relayAll)) →
    arena ⊆ middle → relayAll ⊆ middle →
    Disjoint arena (nativeAll ∪ relayAll) →
    Disjoint (arena ∪ (nativeAll ∪ relayAll)) foreign →
    finiteRegionCharge P (A.finsetCells \ physical) = 0 →
    finiteRegionCharge P (wrapper ∩ foreign) = 0 →
    ordinary ∪ Finset.univ.biUnion corner = caps \ (foreign ∪ nativeAll) →
    Disjoint ordinary (Finset.univ.biUnion corner) →
    FiniteRegionTiling P ordinary →
    (Pairwise fun i j : κ ⊕ σ => Disjoint (Sum.elim native relay i) (Sum.elim native relay j)) →
    (Pairwise fun i j => Disjoint (corner i) (corner j)) →
    (∀ i, old i ⊆ native i) →
    (∀ i, FiniteRegionTiling P ((native i \ old i) ∪ nativeOutput i)) →
    (∀ i, FiniteRegionTiling P ((corner i ∪ relay i) ∪ capOutput i)) →
    (∀ i : κ ⊕ σ, Sum.elim nativeOutput capOutput i ⊆ arena) →
    (Pairwise fun i j : κ ⊕ σ => Disjoint (Sum.elim nativeOutput capOutput i) (Sum.elim nativeOutput capOutput j)) →
    (finiteRegionCharge P (arena \ outputs) = 0 → FiniteRegionTiling P (arena \ outputs)) →
    FiniteRegionTiling P ((wrapper \ physical) \ foreign) := by sorry
