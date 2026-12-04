-- Prove2me | Definitions.hex_61.hex_35.Def_RectangleTilingsMultipleWaitingCarriers
-- name    : RectangleTilingsMultipleWaitingCarriers
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:23:08.781751+00:00
-- url     : https://prove2.me/theorems/6135b3b4-6cd1-52b6-906c-b85b15660a40
-- title:
--   RectangleTilingsMultipleWaitingCarriers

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
import Definitions.hex_ab.hex_04.Def_RectangleTilingsDenseIdle
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Fill the empty cells inside all waiting dense carriers simultaneously. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

/-- A finite disjoint family of waiting carriers can be opened
simultaneously. Every occupied cell and other reserve stays excluded. -/
theorem finiteRegionTiling_fill_waiting_carriers {d : ℕ} {P : Finset (Box d)} {ι : Type*}
    (whole reserves : Finset (Site d)) (I : Finset ι) (carrier kept : ι → Finset (Site d))
    (hin : ∀ i ∈ I, carrier i ⊆ whole) (hkeep : ∀ i ∈ I, kept i ⊆ carrier i)
    (hdis : (I : Set ι).PairwiseDisjoint carrier)
    (hclear : ∀ i ∈ I, Disjoint (carrier i) reserves)
    (houtside : FiniteRegionTiling P (whole \ (reserves ∪ I.biUnion carrier)))
    (hinside : ∀ i ∈ I, FiniteRegionTiling P (carrier i \ kept i)) :
    FiniteRegionTiling P (whole \ (reserves ∪ I.biUnion kept)) := by
  have hES : ∀ i ∈ I, carrier i ⊆ whole \ reserves := by
    intro i hi u hu
    exact Finset.mem_sdiff.mpr ⟨hin i hi hu, fun hr => Finset.disjoint_left.mp (hclear i hi) hu hr⟩
  have hsdiff (U : Finset (Site d)) : (whole \ reserves) \ U = whole \ (reserves ∪ U) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have ht := finiteRegionTiling_punctures_of_enclosures (whole \ reserves) I carrier kept
    hES hkeep hdis (by rwa [hsdiff]) hinside
  rwa [hsdiff] at ht

end ContinuousRectangleTilings.TypedParticle


