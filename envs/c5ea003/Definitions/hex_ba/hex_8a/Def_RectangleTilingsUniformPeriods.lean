-- Prove2me | Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
-- name    : RectangleTilingsUniformPeriods
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:55:44.689987+00:00
-- url     : https://prove2.me/theorems/ba8a8484-5fc1-5262-bc72-e8426e115264
-- title:
--   RectangleTilingsUniformPeriods

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Definitions.hex_88.hex_2b.Def_RectangleTilingsSparseMotionStage
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree

/-!
# Geometric cutoffs chosen before the common period

Fix the least common multiple of the original side lengths once. Every
admissible period is a multiple of it. All periodic geometry cutoffs can
therefore be chosen once at that fixed period, before choosing a larger
working period.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def leastSidePeriod {d : ℕ} (P : Finset (Box d)) : ℕ :=
  (P.product (Finset.univ : Finset (Fin d))).lcm (fun t => (t.1 t.2 : ℕ))

theorem leastSidePeriod_pos {d : ℕ} (P : Finset (Box d)) : 0 < leastSidePeriod P := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro t _
  exact ne_of_gt (t.1 t.2).pos

theorem side_dvd_leastSidePeriod {d : ℕ} {P : Finset (Box d)} {R : Box d} (hR : R ∈ P) (i : Fin d) :
    (R i : ℕ) ∣ leastSidePeriod P :=
  Finset.dvd_lcm (s := P.product (Finset.univ : Finset (Fin d))) (b := (R, i))
    (f := fun t : Box d × Fin d => (t.1 t.2 : ℕ))
    (Finset.mem_product.mpr ⟨hR, Finset.mem_univ i⟩)

theorem leastSidePeriod_dvd {d : ℕ} {P : Finset (Box d)} {M : ℕ}
    (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) : leastSidePeriod P ∣ M := by
  apply Finset.lcm_dvd
  intro t ht
  exact hM t.1 (Finset.mem_product.mp ht).1 t.2



theorem TwoAxisCondition.exists_periodicAxisBoxTiling_uniform_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ B : HalfOpenLatticeBox 3, (∀ i, (C : ℤ) ≤ B.upper i - B.lower i) →
      (∃ i, (M : ℤ) ∣ B.upper i - B.lower i) → FiniteRegionTiling P B.finsetCells := by
  obtain ⟨C, hfill⟩ := hP.exists_periodicAxisBoxTiling_threshold_three (leastSidePeriod P)
    (fun _ hR i => side_dvd_leastSidePeriod hR i)
  refine ⟨C, fun M hM B hB ⟨i, hi⟩ => hfill B hB ⟨i, ?_⟩⟩
  have hd : (leastSidePeriod P : ℤ) ∣ (M : ℤ) := by exact_mod_cast leastSidePeriod_dvd hM
  exact hd.trans hi



theorem TwoAxisCondition.exists_periodicPuncturedBackground_uniform_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ {ι : Type} (B : HalfOpenLatticeBox 2) (T : Finset ι) (H : ι → HalfOpenLatticeBox 2),
      (∀ i, (C : ℤ) ≤ B.upper i - B.lower i) →
      (∀ t ∈ T, (H t).IsNestedIn B) →
      (∀ t ∈ T, ∀ i, (C : ℤ) ≤ (H t).upper i - (H t).lower i) →
      (∀ t ∈ T, ∀ i, (H t).lower i = B.lower i ∨ (C : ℤ) ≤ (H t).lower i - B.lower i) →
      (∀ t ∈ T, ∀ i, (H t).upper i = B.upper i ∨ (C : ℤ) ≤ B.upper i - (H t).upper i) →
      (∀ t ∈ T, ∀ s ∈ T, t ≠ s → (H t).SeparatedBy (H s) (6 * (C : ℤ))) →
      ∀ (start : ℤ) (height : ℕ), M ∣ height →
      FiniteRegionTiling P (tailPrismCells start height (B.finsetCells \ T.biUnion fun t => (H t).finsetCells)) := by
  obtain ⟨C, hC, hfill⟩ := hP.exists_periodicPuncturedBackground_three (leastSidePeriod P)
    (fun _ hR => side_dvd_leastSidePeriod hR 0)
  refine ⟨C, hC, ?_⟩
  intro M hM ι B T H hB hnest hthick hlo hhi hsep start height hheight
  exact hfill B T H hB hnest hthick hlo hhi hsep start height ((leastSidePeriod_dvd hM).trans hheight)

theorem TwoAxisCondition.exists_sparseMotionStage_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ {ι : Type} (base source : HalfOpenLatticeBox 2) (T : Finset ι)
      (stationary : ι → HalfOpenLatticeBox 2) (axis : Fin 2) (D low high : ℕ) (start : ℤ),
      let moved := source.translate (Pi.single axis (D : ℤ))
      let sweep := source.axisSlab axis (source.lower axis) (source.upper axis + (D : ℤ))
      let holes : Option ι → HalfOpenLatticeBox 2 := fun tag => tag.elim sweep stationary
      let tags : Finset (Option ι) := Finset.cons none (T.map ⟨some, Option.some_injective ι⟩) (by simp)
      (∀ i, (C : ℤ) ≤ base.upper i - base.lower i) →
      (∀ i, (C : ℤ) ≤ source.upper i - source.lower i) →
      C ≤ D → M ∣ D → C ≤ low → C ≤ high → M ∣ low + high →
      (∀ t ∈ tags, (holes t).IsNestedIn base) →
      (∀ t ∈ T, ∀ i, (C : ℤ) ≤ (stationary t).upper i - (stationary t).lower i) →
      (∀ t ∈ tags, ∀ i, (holes t).lower i = base.lower i ∨
        (C : ℤ) ≤ (holes t).lower i - base.lower i) →
      (∀ t ∈ tags, ∀ i, (holes t).upper i = base.upper i ∨
        (C : ℤ) ≤ base.upper i - (holes t).upper i) →
      (∀ t ∈ tags, ∀ s ∈ tags, t ≠ s → (holes t).SeparatedBy (holes s) (6 * (C : ℤ))) →
      let stage := tailPrismCells start (low + high) base.finsetCells
      let others := tailPrismCells start (low + high) (T.biUnion fun t => (stationary t).finsetCells)
      FiniteRegionTiling P (stage \ (others ∪ (tailPrismCells start low source.finsetCells ∪
        tailPrismCells (start + (low : ℤ)) high moved.finsetCells))) ∧
      FiniteRegionTiling P (stage \ (others ∪ (tailPrismCells start low moved.finsetCells ∪
        tailPrismCells (start + (low : ℤ)) high source.finsetCells))) := by
  obtain ⟨C, hC, hfill⟩ := hP.exists_sparseMotionStage_threshold (leastSidePeriod P)
    (fun _ hR i => side_dvd_leastSidePeriod hR i)
  refine ⟨C, hC, ?_⟩
  intro M hM ι base source T stationary axis D low high start
  dsimp only
  intro hbase hsource hD hMD hlo hhi hH hnest hthick hleft hright hsep
  exact hfill base source T stationary axis D low high start hbase hsource hD
    ((leastSidePeriod_dvd hM).trans hMD) hlo hhi ((leastSidePeriod_dvd hM).trans hH)
    hnest hthick hleft hright hsep

theorem TwoAxisCondition.exists_phaseCorrect_join_uniform_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (B : HalfOpenLatticeBox 2) (start : ℤ) (H before after : ℕ),
      (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      before ≤ H → M ∣ H → Nat.ModEq M before after → C ≤ H - before + after →
      FiniteRegionTiling P (tailPrismCells (start + (before : ℤ)) (H - before) B.finsetCells ∪
        tailPrismCells (start + (H : ℤ)) after B.finsetCells) := by
  obtain ⟨C, hfill⟩ := hP.exists_phaseCorrect_join_threshold_three (leastSidePeriod P)
    (fun _ hR i => side_dvd_leastSidePeriod hR i)
  refine ⟨C, fun M hM B start H before after hB hbefore hH hphase hfat => ?_⟩
  exact hfill B start H before after hB hbefore ((leastSidePeriod_dvd hM).trans hH)
    (hphase.of_dvd (leastSidePeriod_dvd hM)) hfat

end ContinuousRectangleTilings


