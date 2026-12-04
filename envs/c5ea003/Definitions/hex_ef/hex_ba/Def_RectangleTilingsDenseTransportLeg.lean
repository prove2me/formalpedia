-- Prove2me | Definitions.hex_ef.hex_ba.Def_RectangleTilingsDenseTransportLeg
-- name    : RectangleTilingsDenseTransportLeg
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:33:24.91885+00:00
-- url     : https://prove2.me/theorems/efba4b07-ff64-5996-a100-d78ae6702200
-- title:
--   RectangleTilingsDenseTransportLeg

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
import Definitions.hex_48.hex_3e.Def_RectangleTilingsDenseCarrierDetour
import Definitions.hex_10.hex_12.Def_RectangleTilingsDenseParticleBoundaryMotion
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_dd.hex_6c.Def_RectangleTilingsParticleRestGaps
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Moving an extreme macro-particle between its carrier and sparse parking. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open TypedParticle SparseDetours SparseDetourStages

/-- Two checked local stages move an extreme cell to parking. They
leave every other occupied cell and sparse column in the same position. -/
theorem exists_macro_to_parking_stage_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a)
      (foreign : Boundary a) (carrierAnchor : Site 2) (sizes : Box 2) (axis : Fin 2)
      (I : Finset (Offset sizes)) (source : Offset sizes) (height : Offset sizes → ℕ)
      (D g N B0 low high : ℕ) (start : ℤ) (park : Site 2),
      let B := macroGridBox carrierAnchor a sizes
      let p := macroCellAnchor carrierAnchor a source
      let q := p + Pi.single axis (D : ℤ)
      let E := B.axisSlab axis (B.lower axis) (q axis + (a : ℤ))
      let dense := Boundary.macroSubset carrierAnchor a ha sizes I height
      let tags := holeTags foreign.anchors
      let O := taggedHole B (square a)
      let H := low + high
      C ≤ M → C ≤ a → C ≤ low → C ≤ high → M ∣ H → M ∣ D → 6 * C ≤ g →
      StageGeometry C base foreign.anchors (square a) E →
      StageGeometry C base foreign.anchors (square a) B →
      (a : ℤ) ≤ q axis + (a : ℤ) - B.upper axis → B.upper axis ≤ q axis →
      source ∉ I → (∀ o ∈ I, (o axis).val ≤ (source axis).val) →
      foreign.Fits base.finsetCells H → (∀ o ∈ I, height o ≤ H) →
      tags.card ≤ N → a ≤ B0 → (∀ i, B.upper i - B.lower i ≤ (B0 : ℤ)) →
      BoundaryMargin a g base q → BoundaryMargin a g base park →
      (∀ i, Int.ModEq (M : ℤ) (q i) (park i)) →
      (∀ i, 2 * reach N M B0 a g + (a : ℤ) + 2 * (g : ℤ) ≤ base.upper i - base.lower i) →
      (∀ t ∈ tags, (square a q).SeparatedBy (O t) (isolation N M B0 a g)) →
      (∀ t ∈ tags, (square a park).SeparatedBy (O t) (isolation N M B0 a g)) →
      ∃ hf : Disjoint foreign.footprints dense.footprints,
        let stable := foreign.append dense hf
        let A := Boundary.single a p low
        let Z := Boundary.single a park (5 * H - high)
        ∃ hi : Disjoint stable.footprints A.footprints, ∃ ho : Disjoint stable.footprints Z.footprints,
          PositiveBoundaryStage P base.finsetCells (stable.append A hi)
            ((stable.append Z ho).shiftHeight H) ∅ start (H + 5 * H) ∧
          PositiveBoundaryStage P base.finsetCells (stable.append (Boundary.single a park low) ho)
            ((stable.append A hi).shiftHeight (5 * H)) ∅ start (5 * H + H) := by
  obtain ⟨CE, hCE, hextract⟩ := exists_macro_extraction_boundary_stage_uniform_threshold hP
  obtain ⟨CD, _, hdetour⟩ := exists_denseCarrierDetour_uniform_threshold hP
  obtain ⟨CJ, hjoin⟩ := ParticleRestGaps.exists_positive_spanning_join_uniform_threshold hP
  let C := max CE (max CD CJ)
  have hEC : CE ≤ C := le_max_left _ _
  have hDC : CD ≤ C := (le_max_left CD CJ).trans (le_max_right _ _)
  have hJC : CJ ≤ C := (le_max_right CD CJ).trans (le_max_right _ _)
  refine ⟨C, hCE.trans_le hEC, ?_⟩
  intro M hM base a ha foreign carrierAnchor sizes axis I source height D g N B0 low high start park
  dsimp only
  intro hCP haC hl hh hH hD hg hE hB hExt hqEnd hmem hmax hFit hTypes
    hcount hB0 hwidth hq hp hres hroom hIsoQ hIsoP
  let H := low + high
  let q := macroCellAnchor carrierAnchor a source + Pi.single axis (D : ℤ)
  have hMore : H ≤ 5 * H := by omega
  obtain ⟨hFD, hi, hm, hLeft, _⟩ := hextract M hM base a ha foreign carrierAnchor sizes axis
    I source height D low high start (hE.mono hEC) (hEC.trans haC) hExt hqEnd hD
    (hEC.trans hl) (hEC.trans hh) hH hmem hmax hFit hTypes
  have hFit' := ParticleRestGaps.fits_of_le hFit hMore
  obtain ⟨hFD', hm', ho, hRight⟩ := hdetour M hM N B0 a g low high ha base foreign carrierAnchor sizes
    I height (start + (H : ℤ)) q park (hDC.trans hCP) (hDC.trans haC) (hDC.trans hl) (hDC.trans hh)
    hH ((Nat.mul_le_mul_left 6 hDC).trans hg) hcount hB0 hwidth (hB.mono hDC) hFit'
    (fun o ho => (hTypes o ho).trans hMore) hq hp hres hroom hIsoQ hIsoP
  let context := foreign.append (Boundary.macroSubset carrierAnchor a ha sizes I height) hFD
  let middle := context.append (Boundary.single a q low) hm
  have hDepth (x : Site 2) (hx : x ∈ middle.anchors) := (hLeft.outputFits x hx).1
  have hPhase : PhaseMatched M middle middle := ⟨rfl, fun _ _ => rfl⟩
  have hj := hjoin M hM a middle middle start H 0 (hJC.trans haC) hDepth hH (dvd_zero M) hPhase
  rw [ParticleRestGaps.spanningJoin_eq_joinRegion _ _ _ _ _ hDepth, Nat.add_zero] at hj
  refine ⟨hFD, hi, ho, ?_, ?_⟩
  · simpa only [Finset.empty_union] using hLeft.append hRight hj
  · obtain ⟨_, _, hmOut, hBack⟩ := hdetour M hM N B0 a g low high ha base foreign carrierAnchor sizes
      I height start park q (hDC.trans hCP) (hDC.trans haC) (hDC.trans hl) (hDC.trans hh)
      hH ((Nat.mul_le_mul_left 6 hDC).trans hg) hcount hB0 hwidth (hB.mono hDC) hFit'
      (fun o ho => (hTypes o ho).trans hMore) hp hq (fun i => (hres i).symm) hroom hIsoP hIsoQ
    obtain ⟨_, _, _, _, hInto⟩ := hextract M hM base a ha foreign carrierAnchor sizes axis I source height
      D low high (start + ((5 * H : ℕ) : ℤ)) (hE.mono hEC) (hEC.trans haC) hExt hqEnd hD
      (hEC.trans hl) (hEC.trans hh) hH hmem hmax hFit hTypes
    let emitted := context.append (Boundary.single a q (5 * H - high)) hmOut
    have hb : 5 * H - high = 4 * H + low := by dsimp [H]; omega
    have hCong : Nat.ModEq M (5 * H - high) low := by
      rw [hb]
      have hn : Nat.ModEq M (4 * H) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hH 4)
      simpa only [zero_add] using hn.add (Nat.ModEq.refl low)
    have hMatch : PhaseMatched M emitted middle := by
      refine ⟨rfl, fun u _ => ?_⟩
      change Nat.ModEq M (if u ∈ context.anchors then context.height u else 5 * H - high)
        (if u ∈ context.anchors then context.height u else low)
      split
      · rfl
      · exact hCong
    have hBefore (x : Site 2) (hx : x ∈ emitted.anchors) := (hBack.outputFits x hx).1
    have h5 : M ∣ 5 * H := dvd_mul_of_dvd_right hH 5
    have hJ := hjoin M hM a emitted middle start (5 * H) 0 (hJC.trans haC)
      hBefore h5 (dvd_zero M) hMatch
    rw [ParticleRestGaps.spanningJoin_eq_joinRegion _ _ _ _ _ hBefore, Nat.add_zero] at hJ
    simpa only [Finset.empty_union] using hBack.append hInto hJ

end ContinuousRectangleTilings.ParticleBoundaryStages


