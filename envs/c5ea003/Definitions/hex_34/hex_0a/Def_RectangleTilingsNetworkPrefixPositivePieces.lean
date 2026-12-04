-- Prove2me | Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
-- name    : RectangleTilingsNetworkPrefixPositivePieces
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:54:01.522483+00:00
-- url     : https://prove2.me/theorems/340a31c2-95ef-54dd-9dae-dbcbb9c11e28
-- title:
--   RectangleTilingsNetworkPrefixPositivePieces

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_b5.hex_54.Def_RectangleTilingsEventBands
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Positive pieces of the network prefix converter

The network and room cells use two periodic base sides. The exterior
uses a positive projected tiling through the whole periodic height.
All overlays preserve the literal prefix, tail, and export sets.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings









/-- Overlay the two positive lower pieces with an upper filling that
omits literal exports. The exports remain exactly the declared
additional omissions of the whole converter. -/
theorem networkPrefix_assemble_with_exports {P : Finset (Box 4)}
    (i : Fin 4) (start : ℤ) (front rear : ℕ) (base arena input output : Finset (Site 3))
    (exports : Finset (Site 4))
    (hArena : arena ⊆ base) (hInput : input ⊆ arena) (hOutput : output ⊆ arena)
    (hExports : exports ⊆ extrudedRegion i (start + (front : ℤ)) rear (arena \ output))
    (hExterior : FiniteRegionTiling P (extrudedRegion i start (front + rear) (base \ arena)))
    (hLower : FiniteRegionTiling P (extrudedRegion i start front (arena \ input)))
    (hUpper : FiniteRegionTiling P
      (extrudedRegion i (start + (front : ℤ)) rear (arena \ output) \ exports)) :
    let holes := extrudedRegion i start front input ∪ extrudedRegion i (start + (front : ℤ)) rear output
    FiniteRegionTiling P (extrudedRegion i start (front + rear) base \ (holes ∪ exports)) := by
  let exterior := extrudedRegion i start (front + rear) (base \ arena)
  let lower := extrudedRegion i start front (arena \ input)
  let upper := extrudedRegion i (start + (front : ℤ)) rear (arena \ output)
  let holes := extrudedRegion i start front input ∪ extrudedRegion i (start + (front : ℤ)) rear output
  obtain ⟨hLU, hExt, hCover⟩ :=
    prefixConverter_region_partition i start front rear base arena input output hArena hInput hOutput
  have hLU' : Disjoint lower upper := hLU
  have hExt' : Disjoint exterior (lower ∪ upper) := hExt
  have hCover' : exterior ∪ (lower ∪ upper) = extrudedRegion i start (front + rear) base \ holes := hCover
  have hSub : lower ∪ (upper \ exports) ⊆ lower ∪ upper :=
    Finset.union_subset Finset.subset_union_left (Finset.sdiff_subset.trans Finset.subset_union_right)
  have hJoin := hExterior.union (hLower.union hUpper (hLU'.mono_right Finset.sdiff_subset))
    (hExt'.mono_right hSub)
  have he :
      exterior ∪ (lower ∪ (upper \ exports)) = (exterior ∪ (lower ∪ upper)) \ exports := by
    ext u
    have hEL : u ∈ exterior → u ∉ exports := fun hu hv =>
      Finset.disjoint_left.mp hExt' hu (Finset.mem_union_right _ (hExports hv))
    have hLL : u ∈ lower → u ∉ exports := fun hu hv => Finset.disjoint_left.mp hLU' hu (hExports hv)
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  change FiniteRegionTiling P (exterior ∪ (lower ∪ (upper \ exports))) at hJoin
  have hDiff : (extrudedRegion i start (front + rear) base \ holes) \ exports =
      extrudedRegion i start (front + rear) base \ (holes ∪ exports) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [he, hCover', hDiff] at hJoin
  exact hJoin















end ContinuousRectangleTilings


