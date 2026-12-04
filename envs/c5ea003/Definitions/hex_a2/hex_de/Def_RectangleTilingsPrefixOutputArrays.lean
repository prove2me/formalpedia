-- Prove2me | Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
-- name    : RectangleTilingsPrefixOutputArrays
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:56:49.530481+00:00
-- url     : https://prove2.me/theorems/a2de6785-bb19-5463-a004-1331d62b2f79
-- title:
--   RectangleTilingsPrefixOutputArrays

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
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Uniform positive outputs for projected-neutral prefix cohorts

The bound on the number of output arrays is fixed by the original palette,
the period and the count of terminal pieces, before choosing clearances or
the output room. Each footprint is individually projected-original tileable.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}



/-- The actual output columns in a room inside the network leave an
upper-region cross-section of zero period-base charge. -/
theorem networkOutput_complement_charge_zero (M : ℕ+) (i : Fin 4)
    {k scale : ℕ} (output : Fin k → Atom P) {O : HalfOpenLatticeBox 3} {Z : Finset (Site 3)}
    (hO : O.finsetCells ⊆ Z)
    (hroom : ∀ j t, O.lower t ≤ (arrayFootprint i (output j) scale).lower t ∧
      (arrayFootprint i (output j) scale).upper t ≤ O.upper t)
    (hcharge : finiteRegionCharge (periodPalette M)
      (Finset.univ.biUnion fun j => (arrayFootprint i (output j) scale).finsetCells) =
        finiteRegionCharge (periodPalette M) Z) :
    finiteRegionCharge (periodPalette M)
      (Z \ (Finset.univ.biUnion fun j => (arrayFootprint i (output j) scale).finsetCells)) = 0 := by
  let T := Finset.univ.biUnion fun j => (arrayFootprint i (output j) scale).finsetCells
  change finiteRegionCharge (periodPalette M) (Z \ T) = 0
  have ht : T ⊆ Z := by
    intro u hu
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
    apply hO
    apply (O.mem_finsetCells_iff u).mpr
    intro t
    have hp := ((arrayFootprint i (output j) scale).mem_finsetCells_iff u).mp hj t
    exact ⟨(hroom j t).1.trans hp.1, hp.2.trans_le (hroom j t).2⟩
  have hsum := finiteRegionCharge_union (periodPalette M) (Z \ T) T Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset ht, hcharge] at hsum
  exact add_right_cancel (hsum.symm.trans (zero_add _).symm)

end ContinuousRectangleTilings.ProjectedArray


