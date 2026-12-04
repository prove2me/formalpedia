-- Prove2me | Definitions.hex_ab.hex_04.Def_RectangleTilingsDenseIdle
-- name    : RectangleTilingsDenseIdle
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:21:51.124696+00:00
-- url     : https://prove2.me/theorems/ab041fb9-9508-5010-9260-1966919ca74d
-- title:
--   RectangleTilingsDenseIdle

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
import Definitions.hex_41.hex_ed.Def_RectangleTilingsAmbientDenseMotion
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Waiting dense carriers

When one particle takes a sparse detour, the remaining dense carrier
can be treated as a single obstacle. Its unoccupied grid cells fill
independently over the entire periodic height.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle



/-- While its occupied cells are reserved, the dense carrier fills over
the waiting interval by whole grid cells. -/
theorem exists_denseIdle_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ) (hM : ∀ R ∈ P, (R 0 : ℕ) ∣ M) :
    ∃ C : ℕ, 0 < C ∧ ∀ (B : HalfOpenLatticeBox 2) (grid : ℕ)
      (occ : Finset (RegularBoxCellIndex B grid)) (start : ℤ) (H : ℕ),
      C ≤ grid → (∀ i, (grid : ℤ) ≤ B.upper i - B.lower i) → M ∣ H →
      FiniteRegionTiling P (tailPrismCells start H
        (B.finsetCells \ occ.biUnion fun k => (regularBoxCell B grid k).finsetCells)) := by
  obtain ⟨C, hC, hfill⟩ := hP.exists_tailBoxTiling_threshold_three
  refine ⟨C, hC, fun B grid occ start H hg hB hH => ?_⟩
  have hg0 : 0 < grid := hC.trans_le hg
  apply FiniteRegionTiling.tailPrism Finset.Subset.rfl start H (fun R hR => (hM R hR).trans hH)
  change FiniteRegionTiling (tailPalette P)
    (B.finsetCells \ occ.biUnion (fun k => (regularBoxEnclosure B grid (fun i => (k i).val)
      (fun i => (k i).val + 1)).finsetCells))
  apply finiteRegionTiling_regularBackground B grid hg0 hB occ
    (fun k i => (k i).val) (fun k i => (k i).val + 1)
  · exact fun k _ i => (k i).isLt.le
  · exact fun k _ i => (k i).isLt
  · intro l _
    exact hfill _ (fun i => (Int.ofNat_le.mpr hg).trans (regularBoxCell_width B grid hg0 l i).1)

/-- A stationary carrier may be filled internally after the positive
ambient motion has treated it as a single obstacle. -/
theorem finiteRegionTiling_fill_waiting_carrier {d : ℕ} {P : Finset (Box d)}
    (whole carrier kept motionReserves : Finset (Site d))
    (hcarrier : carrier ⊆ whole) (hkept : kept ⊆ carrier) (hdis : Disjoint carrier motionReserves)
    (houtside : FiniteRegionTiling P (whole \ (carrier ∪ motionReserves)))
    (hinside : FiniteRegionTiling P (carrier \ kept)) :
    FiniteRegionTiling P (whole \ (kept ∪ motionReserves)) := by
  have hd : Disjoint (whole \ (carrier ∪ motionReserves)) (carrier \ kept) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hv).1)
  have he : (whole \ (carrier ∪ motionReserves)) ∪ (carrier \ kept) =
      whole \ (kept ∪ motionReserves) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hu, hno⟩ | ⟨hc, hk⟩)
      · exact ⟨hu, fun h => hno (h.imp (fun hk => hkept hk) id)⟩
      · exact ⟨hcarrier hc, fun h => h.elim hk (Finset.disjoint_left.mp hdis hc)⟩
    · rintro ⟨hu, hn⟩
      by_cases hc : u ∈ carrier
      · exact Or.inr ⟨hc, fun hk => hn (Or.inl hk)⟩
      · exact Or.inl ⟨hu, fun h => h.elim hc (fun hm => hn (Or.inr hm))⟩
  rw [← he]
  exact houtside.union hinside hd

/-- A sparse motion that avoided the whole dense carrier can be used
while the other particles wait in their exact occupied grid cells. -/
theorem sparseMotion_fill_denseCarrier {P : Finset (Box 3)}
    (base carrier kept foreign oldFootprint newFootprint : Finset (Site 2)) (start : ℤ) (H front back : ℕ)
    (hcarrier : carrier ⊆ base) (hkept : kept ⊆ carrier)
    (hdForeign : Disjoint carrier foreign) (hdFrom : Disjoint carrier oldFootprint)
    (hdTo : Disjoint carrier newFootprint)
    (hmove : FiniteRegionTiling P (SparseDetourStages.region base (carrier ∪ foreign) oldFootprint newFootprint
      start H front back))
    (hidle : FiniteRegionTiling P (tailPrismCells start H (carrier \ kept))) :
    FiniteRegionTiling P (SparseDetourStages.region base (kept ∪ foreign) oldFootprint newFootprint
      start H front back) := by
  let A := tailPrismCells start H base
  let B := tailPrismCells start H carrier
  let C := tailPrismCells start H kept
  let R := tailPrismCells start H foreign ∪
    (tailPrismCells start front oldFootprint ∪
      tailPrismCells (start + (H : ℤ) - (back : ℤ)) back newFootprint)
  have hsub {S T : Finset (Site 2)} (hST : S ⊆ T) :
      tailPrismCells start H S ⊆ tailPrismCells start H T := by
    intro u hu
    obtain ⟨hl, hh, hu'⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, hST hu'⟩
  have hdis : Disjoint B R := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have h := ((mem_tailPrismCells _ _ _ u).mp hu).2.2
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.disjoint_left.mp hdForeign h ((mem_tailPrismCells _ _ _ u).mp hv).2.2
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.disjoint_left.mp hdFrom h ((mem_tailPrismCells _ _ _ u).mp hv).2.2
      · exact Finset.disjoint_left.mp hdTo h ((mem_tailPrismCells _ _ _ u).mp hv).2.2
  have hsdiff : B \ C = tailPrismCells start H (carrier \ kept) := by
    ext u
    simp only [B, C, Finset.mem_sdiff, mem_tailPrismCells]
    tauto
  have he (F : Finset (Site 2)) :
      (A \ (tailPrismCells start H F ∪ R)) =
      SparseDetourStages.region base (F ∪ foreign) oldFootprint newFootprint start H front back := by
    ext u
    simp only [A, R, SparseDetourStages.region, mem_tailPrismCells, Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [← he kept]
  apply finiteRegionTiling_fill_waiting_carrier A B C R (hsub hcarrier) (hsub hkept) hdis
  · rw [he carrier]
    exact hmove
  · rwa [hsdiff]

end ContinuousRectangleTilings.TypedParticle


