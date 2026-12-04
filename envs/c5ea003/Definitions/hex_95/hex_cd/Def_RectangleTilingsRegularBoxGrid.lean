-- Prove2me | Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
-- name    : RectangleTilingsRegularBoxGrid
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:34:42.211763+00:00
-- url     : https://prove2.me/theorems/95cdef50-088a-51a5-8600-8b50124bc29a
-- title:
--   RectangleTilingsRegularBoxGrid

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
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Regular rectangular integer-grid cells

Products of the verified regular interval cells partition the actual integer
box into disjoint rectangles. Enclosures whose endpoints are actual grid
cuts never partly cut a cell: any cell that meets one is contained in it.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def regularBoxWidth {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) : ℕ :=
  (B.upper i - B.lower i).toNat

abbrev RegularBoxCellIndex {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ) :=
  (i : Fin d) → Fin (regularBoxWidth B i / C)

/-- All enclosure endpoints are literal cuts of the original grid. -/
def regularBoxEnclosure {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ)
    (lo hi : Fin d → ℕ) : HalfOpenLatticeBox d :=
  ⟨fun i => regularIntervalCut (B.lower i) (regularBoxWidth B i) C (lo i),
    fun i => regularIntervalCut (B.lower i) (regularBoxWidth B i) C (hi i)⟩

def regularBoxCell {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ)
    (k : RegularBoxCellIndex B C) : HalfOpenLatticeBox d :=
  regularBoxEnclosure B C (fun i => (k i).val) (fun i => (k i).val + 1)

theorem regularBoxWidth_cast {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ)
    (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i) (i : Fin d) :
    (regularBoxWidth B i : ℤ) = B.upper i - B.lower i :=
  Int.toNat_of_nonneg ((Int.natCast_nonneg C).trans (hB i))

theorem regularBoxWidth_ge {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ)
    (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i) (i : Fin d) : C ≤ regularBoxWidth B i := by
  have h := hB i
  rw [← regularBoxWidth_cast B C hB i] at h
  exact_mod_cast h

theorem regularBoxCell_width {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ) (hC : 0 < C)
    (k : RegularBoxCellIndex B C) (i : Fin d) :
    (C : ℤ) ≤ (regularBoxCell B C k).upper i - (regularBoxCell B C k).lower i ∧
      (regularBoxCell B C k).upper i - (regularBoxCell B C k).lower i ≤ 2 * (C : ℤ) :=
  regularIntervalCut_width (B.lower i) (regularBoxWidth B i) C (k i).val hC (k i).isLt

theorem regularBoxCell_subset {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ) (hC : 0 < C)
    (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i) (k : RegularBoxCellIndex B C) :
    (regularBoxCell B C k).finsetCells ⊆ B.finsetCells := by
  intro u hu
  apply (B.mem_finsetCells_iff u).mpr
  intro i
  have hi := ((regularBoxCell B C k).mem_finsetCells_iff u).mp hu i
  have hs := regularIntervalCut_strictMonoOn (B.lower i) (regularBoxWidth B i) C hC
  have hlo := hs.monotoneOn (Nat.zero_le (regularBoxWidth B i / C)) (k i).isLt.le (Nat.zero_le (k i).val)
  have hhi := hs.monotoneOn (Nat.succ_le_of_lt (k i).isLt)
    (le_rfl : regularBoxWidth B i / C ≤ regularBoxWidth B i / C) (Nat.succ_le_of_lt (k i).isLt)
  rw [regularIntervalCut_start _ _ _ hC (regularBoxWidth_ge B C hB i)] at hlo
  rw [regularIntervalCut_end, regularBoxWidth_cast B C hB i] at hhi
  change regularIntervalCut (B.lower i) (regularBoxWidth B i) C ((k i).val + 1) ≤
    B.lower i + (B.upper i - B.lower i) at hhi
  change regularIntervalCut (B.lower i) (regularBoxWidth B i) C (k i).val ≤ u i ∧
    u i < regularIntervalCut (B.lower i) (regularBoxWidth B i) C ((k i).val + 1) at hi
  constructor <;> omega

/-- Every integer point of the actual box belongs to exactly one product
of its regular interval cells. -/
theorem existsUnique_regularBoxCell {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ) (hC : 0 < C)
    (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i) (u : Site d) (hu : u ∈ B.finsetCells) :
    ∃! k : RegularBoxCellIndex B C, u ∈ (regularBoxCell B C k).finsetCells := by
  have hc (i : Fin d) : ∃! k : Fin (regularBoxWidth B i / C),
      regularIntervalCut (B.lower i) (regularBoxWidth B i) C k.val ≤ u i ∧
      u i < regularIntervalCut (B.lower i) (regularBoxWidth B i) C (k.val + 1) := by
    apply existsUnique_regularIntervalCell _ _ _ hC (regularBoxWidth_ge B C hB i)
    have hi := (B.mem_finsetCells_iff u).mp hu i
    rw [regularBoxWidth_cast B C hB i]
    constructor <;> omega
  let k : RegularBoxCellIndex B C := fun i => (hc i).choose
  have hk : u ∈ (regularBoxCell B C k).finsetCells := by
    apply ((regularBoxCell B C k).mem_finsetCells_iff u).mpr
    intro i
    exact (hc i).choose_spec.1
  refine ⟨k, hk, fun l hl => ?_⟩
  funext i
  exact (hc i).choose_spec.2 (l i) (((regularBoxCell B C l).mem_finsetCells_iff u).mp hl i)

theorem regularBoxCells_pairwiseDisjoint {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ) (hC : 0 < C)
    (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i) :
    (Set.univ : Set (RegularBoxCellIndex B C)).PairwiseDisjoint
      (fun k => (regularBoxCell B C k).finsetCells) := by
  intro k _ l _ hkl
  apply Finset.disjoint_left.mpr
  intro u huk hul
  obtain ⟨m, _, hm⟩ := existsUnique_regularBoxCell B C hC hB u (regularBoxCell_subset B C hC hB k huk)
  exact hkl ((hm k huk).trans (hm l hul).symm)





private theorem regularIntervalCell_index_bounds_of_overlap (start : ℤ) (N C : ℕ) (hC : 0 < C)
    (k : Fin (N / C)) (lo hi : ℕ) (hlo : lo ≤ N / C) (hhi : hi ≤ N / C)
    (u : ℤ) (hk : regularIntervalCut start N C k.val ≤ u ∧ u < regularIntervalCut start N C (k.val + 1))
    (he : regularIntervalCut start N C lo ≤ u ∧ u < regularIntervalCut start N C hi) :
    lo ≤ k.val ∧ k.val + 1 ≤ hi := by
  have hs := regularIntervalCut_strictMonoOn start N C hC
  constructor
  · by_contra! h
    have hh := hs.monotoneOn (Nat.succ_le_of_lt k.isLt) hlo (Nat.succ_le_of_lt h)
    change regularIntervalCut start N C (k.val + 1) ≤ regularIntervalCut start N C lo at hh
    omega
  · by_contra! h
    have hh := hs.monotoneOn hhi k.isLt.le (Nat.le_of_lt_succ h)
    omega

/-- Contact with an aligned enclosure forces containment of the entire
cell, not merely of its intersection with the enclosure. -/
theorem regularBoxCell_meets_enclosure_index_bounds {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ)
    (hC : 0 < C) (lo hi : Fin d → ℕ)
    (hlo : ∀ i, lo i ≤ regularBoxWidth B i / C) (hhi : ∀ i, hi i ≤ regularBoxWidth B i / C)
    (k : RegularBoxCellIndex B C)
    (hmeet : ((regularBoxCell B C k).finsetCells ∩ (regularBoxEnclosure B C lo hi).finsetCells).Nonempty) :
    ∀ i, lo i ≤ (k i).val ∧ (k i).val + 1 ≤ hi i := by
  obtain ⟨u, hu⟩ := hmeet
  obtain ⟨huk, hue⟩ := Finset.mem_inter.mp hu
  intro i
  exact regularIntervalCell_index_bounds_of_overlap _ _ _ hC (k i) (lo i) (hi i) (hlo i) (hhi i) (u i)
    (((regularBoxCell B C k).mem_finsetCells_iff u).mp huk i)
    (((regularBoxEnclosure B C lo hi).mem_finsetCells_iff u).mp hue i)

theorem regularBoxCell_subset_enclosure_of_index_bounds {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ)
    (hC : 0 < C) (lo hi : Fin d → ℕ)
    (hlo : ∀ i, lo i ≤ regularBoxWidth B i / C) (hhi : ∀ i, hi i ≤ regularBoxWidth B i / C)
    (k : RegularBoxCellIndex B C) (hk : ∀ i, lo i ≤ (k i).val ∧ (k i).val + 1 ≤ hi i) :
    (regularBoxCell B C k).finsetCells ⊆ (regularBoxEnclosure B C lo hi).finsetCells := by
  intro u hu
  apply ((regularBoxEnclosure B C lo hi).mem_finsetCells_iff u).mpr
  intro i
  have hs := regularIntervalCut_strictMonoOn (B.lower i) (regularBoxWidth B i) C hC
  have hleft := hs.monotoneOn (hlo i) (k i).isLt.le (hk i).1
  have hright := hs.monotoneOn (Nat.succ_le_of_lt (k i).isLt) (hhi i) (hk i).2
  have hcell := ((regularBoxCell B C k).mem_finsetCells_iff u).mp hu i
  exact ⟨hleft.trans hcell.1, hcell.2.trans_le hright⟩

theorem regularBoxCell_meets_enclosure_subset {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ)
    (hC : 0 < C) (lo hi : Fin d → ℕ)
    (hlo : ∀ i, lo i ≤ regularBoxWidth B i / C) (hhi : ∀ i, hi i ≤ regularBoxWidth B i / C)
    (k : RegularBoxCellIndex B C)
    (hmeet : ((regularBoxCell B C k).finsetCells ∩ (regularBoxEnclosure B C lo hi).finsetCells).Nonempty) :
    (regularBoxCell B C k).finsetCells ⊆ (regularBoxEnclosure B C lo hi).finsetCells :=
  regularBoxCell_subset_enclosure_of_index_bounds B C hC lo hi hlo hhi k
    (regularBoxCell_meets_enclosure_index_bounds B C hC lo hi hlo hhi k hmeet)

theorem regularBoxEnclosure_subset {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ) (hC : 0 < C)
    (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i) (lo hi : Fin d → ℕ)
    (hlo : ∀ i, lo i ≤ regularBoxWidth B i / C) (hhi : ∀ i, hi i ≤ regularBoxWidth B i / C) :
    (regularBoxEnclosure B C lo hi).finsetCells ⊆ B.finsetCells := by
  intro u hu
  apply (B.mem_finsetCells_iff u).mpr
  intro i
  have hs := regularIntervalCut_strictMonoOn (B.lower i) (regularBoxWidth B i) C hC
  have hleft := hs.monotoneOn (Nat.zero_le (regularBoxWidth B i / C)) (hlo i) (Nat.zero_le (lo i))
  have hright := hs.monotoneOn (hhi i) (le_rfl : regularBoxWidth B i / C ≤ regularBoxWidth B i / C) (hhi i)
  rw [regularIntervalCut_start _ _ _ hC (regularBoxWidth_ge B C hB i)] at hleft
  rw [regularIntervalCut_end, regularBoxWidth_cast B C hB i] at hright
  have hu' := ((regularBoxEnclosure B C lo hi).mem_finsetCells_iff u).mp hu i
  change regularIntervalCut (B.lower i) (regularBoxWidth B i) C (lo i) ≤ u i ∧
    u i < regularIntervalCut (B.lower i) (regularBoxWidth B i) C (hi i) at hu'
  constructor <;> omega





def regularBackgroundCellIndices {d : ℕ} {ι : Type*} (B : HalfOpenLatticeBox d) (C : ℕ)
    (T : Finset ι) (lo hi : ι → Fin d → ℕ) : Finset (RegularBoxCellIndex B C) := by
  classical
  exact Finset.univ.filter fun k => ∀ t ∈ T,
    Disjoint (regularBoxCell B C k).finsetCells (regularBoxEnclosure B C (lo t) (hi t)).finsetCells

/-- The remaining cells partition the exact complement of any finite
collection of aligned enclosures. The enclosures may overlap. -/
theorem regularBackgroundCells_finsetCover {d : ℕ} {ι : Type*}
    (B : HalfOpenLatticeBox d) (C : ℕ) (hC : 0 < C)
    (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i) (T : Finset ι) (lo hi : ι → Fin d → ℕ)
    (hlo : ∀ t ∈ T, ∀ i, lo t i ≤ regularBoxWidth B i / C)
    (hhi : ∀ t ∈ T, ∀ i, hi t i ≤ regularBoxWidth B i / C) :
    (regularBackgroundCellIndices B C T lo hi).biUnion (fun k => (regularBoxCell B C k).finsetCells) =
      B.finsetCells \ T.biUnion (fun t => (regularBoxEnclosure B C (lo t) (hi t)).finsetCells) := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨k, hk, huk⟩ := Finset.mem_biUnion.mp hu
    have hdisj := (Finset.mem_filter.mp hk).2
    refine Finset.mem_sdiff.mpr ⟨regularBoxCell_subset B C hC hB k huk, ?_⟩
    intro henc
    obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp henc
    exact Finset.disjoint_left.mp (hdisj t ht) huk hut
  · intro hu
    obtain ⟨hub, hue⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨k, huk, _⟩ := existsUnique_regularBoxCell B C hC hB u hub
    apply Finset.mem_biUnion.mpr
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, huk⟩
    intro t ht
    apply Finset.disjoint_left.mpr
    intro v hvk hve
    have hsub := regularBoxCell_meets_enclosure_subset B C hC (lo t) (hi t) (hlo t ht) (hhi t ht) k
      ⟨v, Finset.mem_inter.mpr ⟨hvk, hve⟩⟩
    exact hue (Finset.mem_biUnion.mpr ⟨t, ht, hsub huk⟩)

theorem finiteRegionTiling_regularBackground {d : ℕ} {ι : Type*} {P : Finset (Box d)}
    (B : HalfOpenLatticeBox d) (C : ℕ) (hC : 0 < C)
    (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i) (T : Finset ι) (lo hi : ι → Fin d → ℕ)
    (hlo : ∀ t ∈ T, ∀ i, lo t i ≤ regularBoxWidth B i / C)
    (hhi : ∀ t ∈ T, ∀ i, hi t i ≤ regularBoxWidth B i / C)
    (hfill : ∀ k ∈ regularBackgroundCellIndices B C T lo hi,
      FiniteRegionTiling P (regularBoxCell B C k).finsetCells) :
    FiniteRegionTiling P
      (B.finsetCells \ T.biUnion (fun t => (regularBoxEnclosure B C (lo t) (hi t)).finsetCells)) := by
  rw [← regularBackgroundCells_finsetCover B C hC hB T lo hi hlo hhi]
  apply FiniteRegionTiling.biUnion _ _ ?_ hfill
  intro k _ l _ hkl
  exact regularBoxCells_pairwiseDisjoint B C hC hB (Set.mem_univ k) (Set.mem_univ l) hkl

end ContinuousRectangleTilings


