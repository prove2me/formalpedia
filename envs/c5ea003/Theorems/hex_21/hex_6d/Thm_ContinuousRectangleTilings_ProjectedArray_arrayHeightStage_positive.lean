-- Prove2me | Theorems.hex_21.hex_6d.Thm_ContinuousRectangleTilings_ProjectedArray_arrayHeightStage_positive
-- name    : ContinuousRectangleTilings.ProjectedArray.arrayHeightStage_positive
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:54:25.836492+00:00
-- url     : https://prove2.me/theorems/216dacb8-6fda-5153-b55f-a38dc50494f1
-- title:
--   Positive tiling for pointwise array height increments
-- statement:
--   An array stage with disjoint fixed footprints and a tileable projected background admits the specified height updates. Each increment fits inside the slab and is divisible by that carrier's original tile height. The output is a tiling of the slab outside the input prefixes and updated output tails.
-- source:
--   Lean project Theorems/RectangleTilingsArrayHeightStages.lean, lines 12–109. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.BigOperators.Associated
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Whole positive stages for original upward updates of physical arrays. -/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray
end ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

theorem ContinuousRectangleTilings.ProjectedArray.arrayHeightStage_positive {ι : Type*} (I : Finset ι) (i : Fin 4)
    (M scale H : ℕ) (start : ℤ) (base : Finset (Site 3)) (a : ι → Atom P) (inc : ι → ℕ)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (hH : M ∣ H)
    (hfit : ∀ j ∈ I, (a j).height + inc j ≤ H)
    (hstep : ∀ j ∈ I, ((a j).tile.val i : ℕ) ∣ inc j)
    (hinside : ∀ j ∈ I, (arrayFootprint i (a j) scale).finsetCells ⊆ base)
    (hdis : (I : Set ι).PairwiseDisjoint (fun j => (arrayFootprint i (a j) scale).finsetCells))
    (hbase : FiniteRegionTiling (deleteAxisPalette P i)
      (base \ I.biUnion (fun j => (arrayFootprint i (a j) scale).finsetCells))) :
    FiniteRegionTiling P
      (extrudedRegion i start H base \
        (I.biUnion (fun j => extrudedRegion i start (a j).height (arrayFootprint i (a j) scale).finsetCells) ∪
          I.biUnion (fun j => extrudedRegion i (start + ((a j).height + inc j : ℕ))
            (H - ((a j).height + inc j)) (arrayFootprint i (a j) scale).finsetCells))) := by sorry
