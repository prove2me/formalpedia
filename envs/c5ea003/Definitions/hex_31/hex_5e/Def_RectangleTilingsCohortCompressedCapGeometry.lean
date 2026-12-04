-- Prove2me | Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
-- name    : RectangleTilingsCohortCompressedCapGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:37:20.814801+00:00
-- url     : https://prove2.me/theorems/315edf96-5caf-5e80-94ce-16e5bf02b6de
-- title:
--   RectangleTilingsCohortCompressedCapGeometry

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-! A bounded compressed chart including every actual rectangular hole cut. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

section

variable {V ι : Type} [Fintype V] (B : V → HalfOpenLatticeBox 3)
  (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3)

def cohortPuncturedCells : Finset (Site 3) :=
  Finset.univ.biUnion fun v => (B v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells)

def cohortChartCuts (j : Fin 3) : Finset ℤ :=
  Finset.univ.biUnion fun v => { (B v).lower j, (B v).upper j } ∪
    (old v).biUnion fun p => { (H v p).lower j, (H v p).upper j }







variable {M : ℕ+} {keep : ℕ} (C : ∀ i, FiniteCutCompression (cohortChartCuts B old H i) M keep)



/-- A cube containing the compressed chart, depending only on its counts
and the fixed gap and period parameters. -/
def compressedCohortBoundingCube (M : ℕ+) (keep N oldCount : ℕ) : HalfOpenLatticeBox 3 :=
  ⟨0, fun _ => (M : ℤ) + (N * (2 + oldCount * 2) : ℕ) * (keep + (M : ℤ))⟩



end

theorem AnchoredBox.anchor_mem_finsetCells {Q : Finset (Box 3)} (R : AnchoredBox Q) :
    R.anchor ∈ R.finsetCells := by
  rw [R.mem_finsetCells_iff, R.mem_cells_iff_bounds]
  intro i
  refine ⟨le_rfl, ?_⟩
  have h : 0 < (R.tile.val i : ℤ) := by exact_mod_cast (R.tile.val i).pos
  omega

theorem finiteTileCount_le_regionCard {Q : Finset (Box 3)} (tiles : Finset (AnchoredBox Q))
    (hDisj : (tiles : Set (AnchoredBox Q)).PairwiseDisjoint AnchoredBox.finsetCells)
    {U : Finset (Site 3)} (hU : tiles.biUnion AnchoredBox.finsetCells ⊆ U) :
    tiles.card ≤ U.card := by
  classical
  apply Finset.card_le_card_of_injOn AnchoredBox.anchor
  · intro t ht
    exact hU (Finset.mem_biUnion.mpr ⟨t, ht, t.anchor_mem_finsetCells⟩)
  · intro t ht s hs he
    by_contra hne
    exact Finset.disjoint_left.mp (hDisj ht hs hne) t.anchor_mem_finsetCells
      (he.symm ▸ s.anchor_mem_finsetCells)

end ContinuousRectangleTilings


