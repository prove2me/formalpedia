-- Prove2me | Definitions.hex_75.hex_cf.Def_RectangleTilingsUniformNeutralParticleStages
-- name    : RectangleTilingsUniformNeutralParticleStages
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:39:11.116014+00:00
-- url     : https://prove2.me/theorems/75cfdb8b-680d-538f-bfe7-08b141c9fa79
-- title:
--   RectangleTilingsUniformNeutralParticleStages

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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_7f.hex_27.Def_RectangleTilingsPreparedNeutralReplacement
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_69.hex_3b.Def_RectangleTilingsNeutralParticleStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_2b.hex_5a.Def_RectangleTilingsTileReplacementStages
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Neutral particle stages with the geometric threshold fixed before the period. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

open ParticleBoundaryStages SparseDetourStages SparseDetours
open scoped Classical

theorem exists_neutralBirthDeathStage_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)),
      ∀ {ι : Type} (base F : HalfOpenLatticeBox 2) (T : Finset ι)
        (stationary : ι → HalfOpenLatticeBox 2) (start : ℤ) (H height : ℕ),
        let obstacles := T.biUnion fun t => (stationary t).finsetCells
        StageGeometry C base T stationary F →
        (∀ i, (C : ℤ) ≤ F.upper i - F.lower i) →
        (M : ℕ) ∣ H → height ≤ H → C ≤ height → C ≤ H - height →
        ((M : ℕ) ∣ height ∨ ∃ i, ((M : ℕ) : ℤ) ∣ F.upper i - F.lower i) →
        FiniteRegionTiling P (region base.finsetCells obstacles F.finsetCells F.finsetCells
          start H 0 (H - height)) ∧
        FiniteRegionTiling P (region base.finsetCells obstacles F.finsetCells F.finsetCells
          start H height 0) := by
  let m : ℕ+ := ⟨leastSidePeriod P, leastSidePeriod_pos P⟩
  obtain ⟨C, hC, hfill⟩ := exists_neutralBirthDeathStage_threshold hP m
    (fun _ hR i => side_dvd_leastSidePeriod hR i)
  refine ⟨C, hC, fun M hM {ι} base F T stationary start H height => ?_⟩
  dsimp only
  intro hG hF hH hle hlo hhi hneutral
  have hdiv : (m : ℕ) ∣ (M : ℕ) := leastSidePeriod_dvd hM
  have hdiv' : ((m : ℕ) : ℤ) ∣ ((M : ℕ) : ℤ) := by exact_mod_cast hdiv
  exact hfill base F T stationary start H height hG hF (hdiv.trans hH) hle hlo hhi
    (hneutral.imp (fun hn => hdiv.trans hn) (fun ⟨j, hj⟩ => ⟨j, hdiv'.trans hj⟩))

theorem exists_lineReplacement_stage_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)),
      ∀ {ι : Type} (base : HalfOpenLatticeBox 2) (T : Finset ι)
        (stationary : ι → HalfOpenLatticeBox 2) (axis : Fin 2) (p : Site 2) (a : ℕ) (start z : ℤ),
        let F := macroGridBox p a (axisBar axis M)
        let H := 4 * (M : ℕ)
        let height := canonicalHeight M z
        let obstacles := T.biUnion fun t => (stationary t).finsetCells
        StageGeometry C base T stationary F → C ≤ a → C ≤ (M : ℕ) →
        FiniteRegionTiling P (region base.finsetCells obstacles F.finsetCells F.finsetCells
          start H 0 (H - height)) ∧
        FiniteRegionTiling P (region base.finsetCells obstacles F.finsetCells F.finsetCells
          start H height 0) := by
  obtain ⟨C, hC, hfill⟩ := exists_neutralBirthDeathStage_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM ι base T stationary axis p a start z
  dsimp only
  intro hG ha hperiod
  have hz := canonicalHeight_range M z
  have hw (i : Fin 2) : (C : ℤ) ≤
      (macroGridBox p a (axisBar axis M)).upper i - (macroGridBox p a (axisBar axis M)).lower i :=
    (Int.ofNat_le.mpr ha).trans (macroGrid_thick p a (axisBar axis M) i)
  have hperiodic : ((M : ℕ) : ℤ) ∣
      (macroGridBox p a (axisBar axis M)).upper axis - (macroGridBox p a (axisBar axis M)).lower axis := by
    have hdiv : ((M : ℕ) : ℤ) ∣ ((a * (M : ℕ) : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_left (M : ℕ) a
    change ((M : ℕ) : ℤ) ∣ p axis + ((a * (axisBar axis M axis : ℕ) : ℕ) : ℤ) - p axis
    rwa [add_sub_cancel_left, axisBar_same]
  exact hfill M hM base (macroGridBox p a (axisBar axis M)) T stationary start
    (4 * (M : ℕ)) (canonicalHeight M z) hG hw (dvd_mul_left _ _) (by omega)
    (hperiod.trans hz.1) (by omega) (Or.inr ⟨axis, hperiodic⟩)

theorem exists_phaseZeroReplacement_stage_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)),
      ∀ {ι : Type} (base : HalfOpenLatticeBox 2) (T : Finset ι)
        (stationary : ι → HalfOpenLatticeBox 2) (p : Site 2) (a : ℕ) (start : ℤ),
        let F := runGeometryBox p (fun _ => a)
        let H := 4 * (M : ℕ)
        let obstacles := T.biUnion fun t => (stationary t).finsetCells
        StageGeometry C base T stationary F → C ≤ a → C ≤ (M : ℕ) →
        FiniteRegionTiling P (region base.finsetCells obstacles F.finsetCells F.finsetCells
          start H 0 (H - (M : ℕ))) ∧
        FiniteRegionTiling P (region base.finsetCells obstacles F.finsetCells F.finsetCells
          start H (M : ℕ) 0) := by
  obtain ⟨C, hC, hfill⟩ := exists_neutralBirthDeathStage_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM ι base T stationary p a start
  dsimp only
  intro hG ha hperiod
  have hw (i : Fin 2) : (C : ℤ) ≤ (p i + (a : ℤ)) - p i := by
    rw [add_sub_cancel_left]
    exact_mod_cast ha
  exact hfill M hM base (runGeometryBox p (fun _ => a)) T stationary start
    (4 * (M : ℕ)) (M : ℕ) hG hw (dvd_mul_left _ _) (by omega)
    hperiod (by omega) (Or.inl (dvd_refl _))

/-- Row and column births and deaths, including the exact abstract line
replacement and its actual macro-grid footprint. -/
theorem exists_prepared_lineBoundaryStage_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    : ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)),
      ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a)
      (stable : Boundary a) (axis : Fin 2) (p : Site 2) (start z : ℤ),
      let A := Boundary.ofMacroGrid p a ha (axisBar axis M) (canonicalHeight M z)
      let F := macroGridBox p a (axisBar axis M)
      let H := 4 * (M : ℕ)
      StageGeometry C base stable.anchors (square a) F → C ≤ a → C ≤ (M : ℕ) →
      Nat.ModEq (M : ℕ) a 1 → stable.Fits base.finsetCells H →
      ∃ hc : Disjoint stable.footprints A.footprints,
        PositiveBoundaryStage P base.finsetCells stable (stable.append A hc) ∅ start H ∧
        PositiveBoundaryStage P base.finsetCells (stable.append A hc) stable ∅ start H ∧
        A.footprints = F.finsetCells ∧
        A.inventory M = phaseRow M axis (anchorAtHeight p z) ∧
        (stable.append A hc).inventory M = stable.inventory M + phaseRow M axis (anchorAtHeight p z) ∧
        Replacement P M 0 (A.inventory M) ∧
        Nonempty (ReplacementStage P M base.finsetCells stable 0
          (phaseRow M axis (anchorAtHeight p z)) start H) ∧
        Nonempty (ReplacementStage P M base.finsetCells stable
          (phaseRow M axis (anchorAtHeight p z)) 0 start H) := by
  obtain ⟨C, hC, hline⟩ := exists_lineReplacement_stage_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM base a ha stable axis p start z
  dsimp only
  intro hG hCa hCM hphase hstable
  obtain ⟨hfoot, hgap⟩ := packet_geometry_readback hG
  obtain ⟨hbirth, hdeath⟩ := hline M hM base stable.anchors (square a) axis p a start z hG hCa hCM
  let A := Boundary.ofMacroGrid p a ha (axisBar axis M) (canonicalHeight M z)
  have hA : A.footprints = (macroGridBox p a (axisBar axis M)).finsetCells :=
    Boundary.macro_footprints _ _ _ _ _
  have hH : canonicalHeight M z ≤ 4 * (M : ℕ) := by have := canonicalHeight_range M z; omega
  obtain ⟨hc, hb, hd, hinv⟩ := certify_neutral_boundary_stages ha base
    (macroGridBox p a (axisBar axis M)) stable A start hH hstable hA hfoot hgap
    (fun _ _ => rfl) hbirth hdeath
  have hAi : A.inventory M = phaseRow M axis (anchorAtHeight p z) := by
    rw [Boundary.macro_inventory]
    exact physicalRow_inventory M axis p a (canonicalHeight M z) z hphase (canonicalHeight_modEq M z)
  have hfull : (stable.append A hc).inventory M = stable.inventory M + phaseRow M axis (anchorAtHeight p z) := by
    rw [hinv M, hAi]
  refine ⟨hc, hb, hd, hA, hAi, hfull, ?_, ?_, ?_⟩
  · rw [hAi]
    exact Replacement.line axis (anchorAtHeight p z)
  · exact ⟨⟨stable, stable.append A hc, hb, (add_zero _).symm, hfull⟩⟩
  · exact ⟨⟨stable.append A hc, stable, hd, hfull, (add_zero _).symm⟩⟩

/-- A phase-zero particle is a genuine positive-height `M` column.
Both directions have the literal empty active boundary on one side. -/
theorem exists_prepared_phaseZeroBoundaryStage_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    : ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)),
      ∀ (base : HalfOpenLatticeBox 2) (a : ℕ)
      (stable : Boundary a) (p : Site 2) (start : ℤ),
      let A := Boundary.single a p (M : ℕ)
      let F := square a p
      let H := 4 * (M : ℕ)
      StageGeometry C base stable.anchors (square a) F → C ≤ a → C ≤ (M : ℕ) →
      stable.Fits base.finsetCells H →
      ∃ hc : Disjoint stable.footprints A.footprints,
        PositiveBoundaryStage P base.finsetCells stable (stable.append A hc) ∅ start H ∧
        PositiveBoundaryStage P base.finsetCells (stable.append A hc) stable ∅ start H ∧
        A.footprints = F.finsetCells ∧
        A.inventory M = inventoryAtom M (anchorAtHeight p 0) ∧
        (stable.append A hc).inventory M = stable.inventory M + inventoryAtom M (anchorAtHeight p 0) ∧
        Replacement P M 0 (A.inventory M) ∧
        Nonempty (ReplacementStage P M base.finsetCells stable 0
          (inventoryAtom M (anchorAtHeight p 0)) start H) ∧
        Nonempty (ReplacementStage P M base.finsetCells stable
          (inventoryAtom M (anchorAtHeight p 0)) 0 start H) := by
  obtain ⟨C, hC, hzero⟩ := exists_phaseZeroReplacement_stage_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM base a stable p start
  dsimp only
  intro hG hCa hCM hstable
  have ha : 0 < a := hC.trans_le hCa
  obtain ⟨hfoot, hgap⟩ := packet_geometry_readback hG
  obtain ⟨hbirth, hdeath⟩ := hzero M hM base stable.anchors (square a) p a start hG hCa hCM
  let A := Boundary.single a p (M : ℕ)
  have hA : A.footprints = (square a p).finsetCells := Boundary.single_footprints _ _ _
  obtain ⟨hc, hb, hd, hinv⟩ := certify_neutral_boundary_stages ha base
    (square a p) stable A start (show (M : ℕ) ≤ 4 * (M : ℕ) by omega)
    hstable hA hfoot hgap (fun _ _ => rfl) hbirth hdeath
  have hAi : A.inventory M = inventoryAtom M (anchorAtHeight p 0) := by
    rw [Boundary.single_inventory]
    unfold inventoryAtom
    exact congrArg (fun t : TypeAtPeriod M => ({t} : Inventory M)) (phaseZero_kind M p)
  have hfull : (stable.append A hc).inventory M = stable.inventory M + inventoryAtom M (anchorAtHeight p 0) := by
    rw [hinv M, hAi]
  refine ⟨hc, hb, hd, hA, hAi, hfull, ?_, ?_, ?_⟩
  · rw [hAi]
    exact Replacement.phaseZero p
  · exact ⟨⟨stable, stable.append A hc, hb, (add_zero _).symm, hfull⟩⟩
  · exact ⟨⟨stable.append A hc, stable, hd, hfull, (add_zero _).symm⟩⟩

end ContinuousRectangleTilings.TypedParticle

namespace ContinuousRectangleTilings.RealizedParticleReplacement

open TypedParticle ParticleBoundaryStages

theorem exists_realized_line_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    : ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a)
      (fixed : Boundary a) (axis : Fin 2) (p : Site 2) (z : ℤ)
      (T : BoundaryTransfer P M (a := a) base.finsetCells),
      let A := Boundary.ofMacroGrid p a ha (axisBar axis M) (canonicalHeight M z)
      ∀ hc : Disjoint fixed.footprints A.footprints,
      SparseDetourStages.StageGeometry C base fixed.anchors (SparseDetours.square a)
        (macroGridBox p a (axisBar axis M)) → C ≤ a → C ≤ (M : ℕ) → Nat.ModEq (M : ℕ) a 1 →
      fixed.Fits base.finsetCells (4 * (M : ℕ)) → PhaseMatched (M : ℕ) T.dense (fixed.append A hc) →
      ∀ start : ℤ,
      Realizes P M base.finsetCells fixed 0 (phaseRow M axis (anchorAtHeight p z)) fixed T.sparse start
        (4 * (M : ℕ) + T.duration) ∧
      Realizes P M base.finsetCells fixed (phaseRow M axis (anchorAtHeight p z)) 0 T.sparse fixed start
        (T.duration + 4 * (M : ℕ)) := by
  obtain ⟨Cn, hneutral⟩ := exists_realized_neutral_uniform_threshold hP
  obtain ⟨Cl, hCl, hline⟩ := exists_prepared_lineBoundaryStage_uniform_threshold hP
  refine ⟨max Cn Cl, hCl.trans_le (Nat.le_max_right _ _), ?_⟩
  intro M hM base a ha fixed axis p z T
  dsimp only
  intro hc hG hCa hCM hphase hfixed hmatch start
  have hCna : Cn ≤ a := (Nat.le_max_left _ _).trans hCa
  have hCla : Cl ≤ a := (Nat.le_max_right _ _).trans hCa
  have hClM : Cl ≤ (M : ℕ) := (Nat.le_max_right _ _).trans hCM
  have hfamily (s : ℤ) :
      PositiveBoundaryStage P base.finsetCells fixed
        (fixed.append (Boundary.ofMacroGrid p a ha (axisBar axis M) (canonicalHeight M z)) hc) ∅ s (4 * (M : ℕ)) ∧
      PositiveBoundaryStage P base.finsetCells
        (fixed.append (Boundary.ofMacroGrid p a ha (axisBar axis M) (canonicalHeight M z)) hc) fixed ∅ s (4 * (M : ℕ)) := by
    obtain ⟨hc', hb, hd, _⟩ := hline M hM base a ha fixed axis p s z
      (hG.mono (Nat.le_max_right _ _)) hCla hClM hphase hfixed
    exact ⟨hb, hd⟩
  have hAi : (Boundary.ofMacroGrid p a ha (axisBar axis M) (canonicalHeight M z)).inventory M =
      phaseRow M axis (anchorAtHeight p z) := by
    rw [Boundary.macro_inventory]
    exact physicalRow_inventory M axis p a _ z hphase (canonicalHeight_modEq M z)
  exact hneutral M hM ha fixed _ hc T _ hCna (dvd_mul_left _ _) hAi
    (Replacement.line axis (anchorAtHeight p z)) hmatch hfamily start

theorem exists_realized_phaseZero_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    : ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∀ (base : HalfOpenLatticeBox 2) (a : ℕ)
      (fixed : Boundary a) (p : Site 2) (T : BoundaryTransfer P M (a := a) base.finsetCells),
      let A := Boundary.single a p (M : ℕ)
      ∀ hc : Disjoint fixed.footprints A.footprints,
      SparseDetourStages.StageGeometry C base fixed.anchors (SparseDetours.square a) (SparseDetours.square a p) →
      C ≤ a → C ≤ (M : ℕ) → fixed.Fits base.finsetCells (4 * (M : ℕ)) →
      PhaseMatched (M : ℕ) T.dense (fixed.append A hc) → ∀ start : ℤ,
      Realizes P M base.finsetCells fixed 0 (inventoryAtom M (anchorAtHeight p 0)) fixed T.sparse start
        (4 * (M : ℕ) + T.duration) ∧
      Realizes P M base.finsetCells fixed (inventoryAtom M (anchorAtHeight p 0)) 0 T.sparse fixed start
        (T.duration + 4 * (M : ℕ)) := by
  obtain ⟨Cn, hneutral⟩ := exists_realized_neutral_uniform_threshold hP
  obtain ⟨Cz, hCz, hzero⟩ := exists_prepared_phaseZeroBoundaryStage_uniform_threshold hP
  refine ⟨max Cn Cz, hCz.trans_le (Nat.le_max_right _ _), ?_⟩
  intro M hM base a fixed p T
  dsimp only
  intro hc hG hCa hCM hfixed hmatch start
  have hCna : Cn ≤ a := (Nat.le_max_left _ _).trans hCa
  have hCza : Cz ≤ a := (Nat.le_max_right _ _).trans hCa
  have ha : 0 < a := hCz.trans_le hCza
  have hCzM : Cz ≤ (M : ℕ) := (Nat.le_max_right _ _).trans hCM
  have hfamily (s : ℤ) :
      PositiveBoundaryStage P base.finsetCells fixed (fixed.append (Boundary.single a p (M : ℕ)) hc) ∅ s (4 * (M : ℕ)) ∧
      PositiveBoundaryStage P base.finsetCells (fixed.append (Boundary.single a p (M : ℕ)) hc) fixed ∅ s (4 * (M : ℕ)) := by
    obtain ⟨hc', hb, hd, _⟩ := hzero M hM base a fixed p s (hG.mono (Nat.le_max_right _ _)) hCza hCzM hfixed
    exact ⟨hb, hd⟩
  have hAi : (Boundary.single a p (M : ℕ)).inventory M = inventoryAtom M (anchorAtHeight p 0) := by
    rw [Boundary.single_inventory]
    unfold inventoryAtom
    exact congrArg (fun t : TypeAtPeriod M => ({t} : Inventory M)) (phaseZero_kind M p)
  exact hneutral M hM ha fixed _ hc T _ hCna (dvd_mul_left _ _) hAi (Replacement.phaseZero p) hmatch hfamily start

end ContinuousRectangleTilings.RealizedParticleReplacement


