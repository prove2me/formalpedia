-- Prove2me | Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
-- name    : RectangleTilingsCohortStretchCover
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:36:24.977508+00:00
-- url     : https://prove2.me/theorems/9ea9916b-3224-5ffe-87c3-cda7bbcfae19
-- title:
--   RectangleTilingsCohortStretchCover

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
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching

/-! Exact stretch of a finite positive compressed auxiliary tiling. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Replace every unit lattice cell by its rectangle under the common mesh. -/
abbrev stretchRegion (φ : Fin 3 → ℤ → ℤ) (U : Finset (Site 3)) : Finset (Site 3) :=
  wireGridLiftCells φ U

theorem stretchRegion_box (φ : Fin 3 → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (B : HalfOpenLatticeBox 3) :
    stretchRegion φ B.finsetCells = (stretchedLatticeBox φ B).finsetCells :=
  stretchedLatticeBox_gridPartition φ hφ B

theorem stretchRegion_biUnion {ι : Type*} (φ : Fin 3 → ℤ → ℤ) (I : Finset ι)
    (U : ι → Finset (Site 3)) :
    stretchRegion φ (I.biUnion U) = I.biUnion (fun j => stretchRegion φ (U j)) := by
  ext u
  change u ∈ (I.biUnion U).biUnion _ ↔ u ∈ I.biUnion (fun j => (U j).biUnion _)
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨v, ⟨j, hj, hv⟩, h⟩
    exact ⟨j, hj, v, hv, h⟩
  · rintro ⟨j, hj, v, hv, h⟩
    exact ⟨v, ⟨j, hj, hv⟩, h⟩

theorem stretchRegion_sdiff (φ : Fin 3 → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (U W : Finset (Site 3)) :
    stretchRegion φ (U \ W) = stretchRegion φ U \ stretchRegion φ W := by
  ext u
  change u ∈ (U \ W).biUnion _ ↔ u ∈ U.biUnion _ \ W.biUnion _
  simp only [Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨p, ⟨hp, hn⟩, hu⟩
    refine ⟨⟨p, hp, hu⟩, ?_⟩
    rintro ⟨q, hq, hu'⟩
    by_cases he : p = q
    · exact hn (he.symm ▸ hq)
    · exact Set.disjoint_left.mp (wireGridBlock_cells_disjoint φ hφ he)
        (((wireGridBlock φ p).mem_finsetCells_iff u).mp hu)
        (((wireGridBlock φ q).mem_finsetCells_iff u).mp hu')
  · rintro ⟨⟨p, hp, hu⟩, hn⟩
    exact ⟨p, ⟨hp, fun h => hn ⟨p, h, hu⟩⟩, hu⟩

private theorem strictMono_int_interval_ge (f : ℤ → ℤ) (hf : StrictMono f)
    {a b : ℤ} (hab : a ≤ b) : b - a ≤ f b - f a := by
  apply Int.leInduction (m := a) (motive := fun u _ => u - a ≤ f u - f a) ?_ ?_ b hab
  · simp
  · intro u _ ih
    have hs := hf (show u < u + 1 by omega)
    omega

private theorem latticeBounds_finsetCells_eq {d : ℕ} {P : Finset (Box d)} (A : AnchoredBox P) :
    A.latticeBounds.finsetCells = A.finsetCells := by
  ext u
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, AnchoredBox.mem_finsetCells_iff, A.latticeBounds_cells]

/-- A whole positive auxiliary tile of the compressed cap stretches to
one admissible whole primitive, with its original designated M-side
and arbitrarily long accumulated support retained. -/
def AuxiliaryBasePrimitiveCover.stretchAuxiliaryTiles
    (M c d : ℕ+) (width bound period : ℕ) (hc : width ≤ c) (hd : width ≤ d)
    (hM : (M : ℕ) ∣ period) (φ : Fin 3 → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (hPhase : ∀ j, AdmissibleChargeMesh period (φ j))
    (tiles : Finset (AnchoredBox (auxiliaryBarPalette M c d))) (hBound : tiles.card ≤ bound)
    (hDisj : (tiles : Set (AnchoredBox (auxiliaryBarPalette M c d))).PairwiseDisjoint AnchoredBox.finsetCells) :
    AuxiliaryBasePrimitiveCover M width bound (stretchRegion φ (tiles.biUnion AnchoredBox.finsetCells)) := by
  classical
  have hs (A : ↥tiles) := auxiliaryBarPalette_shape A.val.tile.property
  choose normal hNorm hOther using hs
  let B (A : ↥tiles) := stretchedLatticeBox φ A.val.latticeBounds
  have hW (A : ↥tiles) (j : Fin 3) :
      ((A.val.tile.val j : ℕ) : ℤ) ≤ (B A).upper j - (B A).lower j := by
    have hOrd : A.val.latticeBounds.lower j ≤ A.val.latticeBounds.upper j := by
      change A.val.anchor j ≤ A.val.anchor j + (A.val.tile.val j : ℕ)
      have h := Int.natCast_nonneg (A.val.tile.val j : ℕ)
      omega
    have he := strictMono_int_interval_ge (φ j) (hφ j) hOrd
    change A.val.anchor j + (A.val.tile.val j : ℕ) - A.val.anchor j ≤ (B A).upper j - (B A).lower j at he
    omega
  have hCells (A : ↥tiles) : (B A).finsetCells = stretchRegion φ A.val.finsetCells := by
    change (stretchedLatticeBox φ A.val.latticeBounds).finsetCells = _
    rw [← stretchRegion_box φ hφ, latticeBounds_finsetCells_eq]
  apply AuxiliaryBasePrimitiveCover.ofIndexed B normal (by simpa using hBound)
  · intro A
    have hp := hW A (normal A)
    rw [hNorm] at hp
    refine ⟨sub_pos.mp (lt_of_lt_of_le (Int.ofNat_lt.mpr M.pos) hp), ?_, ?_⟩
    · apply (hPhase (normal A)).dvd_interval (M : ℤ) _ _
        (Int.natCast_dvd_natCast.mpr hM)
      change (M : ℤ) ∣ A.val.anchor (normal A) + (A.val.tile.val (normal A) : ℕ) - A.val.anchor (normal A)
      rw [add_sub_cancel_left, hNorm]
    · intro j hj
      rcases hOther A j hj with h | h
      · have ge : (width : ℤ) ≤ (A.val.tile.val j : ℕ) := by rw [h]; exact_mod_cast hc
        exact ge.trans (hW A j)
      · have ge : (width : ℤ) ≤ (A.val.tile.val j : ℕ) := by rw [h]; exact_mod_cast hd
        exact ge.trans (hW A j)
  · intro A A' hne
    rw [hCells, hCells]
    exact wireGridLiftCells_disjoint φ hφ
      (hDisj A.property A'.property (fun h => hne (Subtype.ext h)))
  · rw [stretchRegion_biUnion]
    ext u
    simp only [hCells, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨A, h⟩ => ⟨A.val, A.property, h⟩, fun ⟨A, hA, hu⟩ => ⟨⟨A, hA⟩, hu⟩⟩

end ContinuousRectangleTilings


