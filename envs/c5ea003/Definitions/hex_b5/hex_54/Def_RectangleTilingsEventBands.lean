-- Prove2me | Definitions.hex_b5.hex_54.Def_RectangleTilingsEventBands
-- name    : RectangleTilingsEventBands
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:52:34.473682+00:00
-- url     : https://prove2.me/theorems/b554aeaa-29a8-5b07-b32f-1873ca832dc2
-- title:
--   RectangleTilingsEventBands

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Literal four-dimensional event prefixes

Starting columns contribute the complement of their footprint in a
neutral work carrier. Ending columns contribute their actual footprint.
The two contributions balance independently at every exact endpoint.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators





/-- A prefix converter leaves exactly F below the event and T above it.
The exterior remains one full-height piece. The split occurs at the
literal event level, with no height gap between the pieces. -/
theorem prefixConverter_region_partition (i : Fin 4) (start : ℤ) (front rear : ℕ)
    (base arena input output : Finset (Site 3))
    (hArena : arena ⊆ base) (hInput : input ⊆ arena) (hOutput : output ⊆ arena) :
    let outside := extrudedRegion i start (front + rear) (base \ arena)
    let below := extrudedRegion i start front (arena \ input)
    let above := extrudedRegion i (start + (front : ℤ)) rear (arena \ output)
    let holes := extrudedRegion i start front input ∪
      extrudedRegion i (start + (front : ℤ)) rear output
    Disjoint below above ∧ Disjoint outside (below ∪ above) ∧
      outside ∪ (below ∪ above) = extrudedRegion i start (front + rear) base \ holes := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hl hh
    have hlo := (mem_extrudedRegion _ _ _ _ _).mp hl
    have hhi := (mem_extrudedRegion _ _ _ _ _).mp hh
    omega
  · apply Finset.disjoint_left.mpr
    intro u hExt hh
    have hn := (Finset.mem_sdiff.mp ((mem_extrudedRegion _ _ _ _ _).mp hExt).2.2).2
    rcases Finset.mem_union.mp hh with h | h <;>
      exact hn (Finset.mem_sdiff.mp ((mem_extrudedRegion _ _ _ _ _).mp h).2.2).1
  · ext u
    simp only [Finset.mem_union, Finset.mem_sdiff, mem_extrudedRegion, Nat.cast_add]
    constructor
    · rintro (⟨hlo, hhi, hb, ha⟩ | (⟨hlo, hhi, ha, hi⟩ | ⟨hlo, hhi, ha, ho⟩))
      · refine ⟨⟨hlo, hhi, hb⟩, ?_⟩
        rintro (⟨_, _, hi⟩ | ⟨_, _, ho⟩)
        · exact ha (hInput hi)
        · exact ha (hOutput ho)
      · refine ⟨⟨hlo, by omega, hArena ha⟩, ?_⟩
        rintro (⟨_, _, hi'⟩ | ⟨hl, _, _⟩)
        · exact hi hi'
        · omega
      · refine ⟨⟨by omega, by omega, hArena ha⟩, ?_⟩
        rintro (⟨_, h', _⟩ | ⟨_, _, ho'⟩)
        · omega
        · exact ho ho'
    · rintro ⟨⟨hlo, hhi, hb⟩, hholes⟩
      by_cases ha : Fin.removeNth i u ∈ arena
      · by_cases ht : u i < start + (front : ℤ)
        · exact Or.inr (Or.inl ⟨hlo, ht, ha, fun hi => hholes (Or.inl ⟨hlo, ht, hi⟩)⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega, ha,
            fun ho => hholes (Or.inr ⟨by omega, by omega, ho⟩)⟩)
      · exact Or.inl ⟨hlo, hhi, hb, ha⟩



end ContinuousRectangleTilings


