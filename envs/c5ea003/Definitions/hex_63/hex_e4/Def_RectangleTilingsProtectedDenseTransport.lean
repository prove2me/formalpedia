-- Prove2me | Definitions.hex_63.hex_e4.Def_RectangleTilingsProtectedDenseTransport
-- name    : RectangleTilingsProtectedDenseTransport
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:35:26.924567+00:00
-- url     : https://prove2.me/theorems/63e46f6b-def3-53d5-813c-7eb85e60c578
-- title:
--   RectangleTilingsProtectedDenseTransport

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
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ef.hex_ba.Def_RectangleTilingsDenseTransportLeg
import Definitions.hex_26.hex_2a.Def_RectangleTilingsDenseMotionStage
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Dense transport with a selected bounded extraction displacement. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open TypedParticle SparseDetours SparseDetourStages

/-- One protected workspace suffices to move an extreme particle to a
specified sparse parking site and to perform the reverse insertion. -/
theorem exists_protected_macro_parking_stage_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (base : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a) (foreign : Boundary a)
      (carrierAnchor : Site 2) (sizes : Box 2) (axis : Fin 2) (I : Finset (Offset sizes))
      (source : Offset sizes) (height : Offset sizes → ℕ) (g S N B0 low high : ℕ)
      (start : ℤ) (park : Site 2),
      let B := macroGridBox carrierAnchor a sizes
      let p := macroCellAnchor carrierAnchor a source
      let Q := denseOutwardWorkspace B axis a S M
      let dense := Boundary.macroSubset carrierAnchor a ha sizes I height
      let tags := holeTags foreign.anchors
      let O := taggedHole B (square a)
      let H := low + high
      C ≤ M → C ≤ a → C ≤ low → C ≤ high → M ∣ H → 6 * C ≤ g → g ≤ S →
      isolation N M B0 a g ≤ (S : ℤ) → StageGeometry C base foreign.anchors (square a) B →
      Q.upper axis + (g : ℤ) ≤ base.upper axis →
      (∀ i ≠ axis, base.lower i + (g : ℤ) ≤ B.lower i ∧ B.upper i + (g : ℤ) ≤ base.upper i) →
      (∀ t ∈ foreign.anchors, Q.SeparatedBy (square a t) (S : ℤ)) →
      source ∉ I → (∀ o ∈ I, (o axis).val ≤ (source axis).val) →
      foreign.Fits base.finsetCells H → (∀ o ∈ I, height o ≤ H) →
      tags.card ≤ N → a ≤ B0 → (∀ i, B.upper i - B.lower i ≤ (B0 : ℤ)) →
      BoundaryMargin a g base park → (∀ i, Int.ModEq (M : ℤ) (p i) (park i)) →
      (∀ i, 2 * reach N M B0 a g + (a : ℤ) + 2 * (g : ℤ) ≤ base.upper i - base.lower i) →
      (∀ t ∈ tags, (square a park).SeparatedBy (O t) (S : ℤ)) →
      ∃ hf : Disjoint foreign.footprints dense.footprints,
        let stable := foreign.append dense hf
        let A := Boundary.single a p low
        let Z := Boundary.single a park (5 * H - high)
        ∃ hi : Disjoint stable.footprints A.footprints, ∃ ho : Disjoint stable.footprints Z.footprints,
          PositiveBoundaryStage P base.finsetCells (stable.append A hi)
            ((stable.append Z ho).shiftHeight H) ∅ start (H + 5 * H) ∧
          PositiveBoundaryStage P base.finsetCells (stable.append (Boundary.single a park low) ho)
            ((stable.append A hi).shiftHeight (5 * H)) ∅ start (5 * H + H) := by
  obtain ⟨C, hC, htransport⟩ := exists_macro_to_parking_stage_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM base a ha foreign carrierAnchor sizes axis I source height g S N B0 low high start park
  dsimp only
  intro hCP haC hl hh hH hg hgS hIso hB hOut hSides hProtected hsrc hExtreme hFit hTypes
    hcount haB hWidth hp hpq hroom hpS
  let B := macroGridBox carrierAnchor a sizes
  let p := macroCellAnchor carrierAnchor a source
  have hpB : (square a p).IsNestedIn B := by
    have h := regularBoxCell_nested B ha (macroGrid_thick carrierAnchor a sizes)
      (macroCellIndex carrierAnchor a ha sizes source)
    rw [← macroCellBox_eq_regularCell carrierAnchor a ha sizes] at h
    exact h
  obtain ⟨D, hD, hqB, hExt, hE, hq, hqIso, hqOther⟩ :=
    exists_denseOutwardWorkspace C a S M g ha (hC.trans_le hCP) base B foreign.anchors
      (square a) p axis hB hpB hg hgS hOut hSides hProtected
  let q := p + Pi.single axis (D : ℤ)
  have hqB' : B.upper axis + (S : ℤ) ≤ q axis := hqB
  have hqEnd : B.upper axis ≤ q axis := by omega
  have hqres (i : Fin 2) : Int.ModEq (M : ℤ) (q i) (park i) := by
    have hpd : (M : ℤ) ∣ (D : ℤ) := by exact_mod_cast hD
    have hd : ((D : ℕ) : ℤ) ≡ 0 [ZMOD (M : ℤ)] := Int.modEq_zero_iff_dvd.mpr hpd
    by_cases hi : i = axis
    · subst i
      have hh' := (Int.ModEq.refl (p axis)).add hd
      exact (by simpa [q] using hh' : Int.ModEq (M : ℤ) (q axis) (p axis)).trans (hpq axis)
    · simpa [q, Pi.single_eq_of_ne hi] using hpq i
  apply htransport M hM base a ha foreign carrierAnchor sizes axis I source height D g N B0 low high
    start park hCP haC hl hh hH hD hg hE hB hExt hqEnd hsrc hExtreme hFit hTypes hcount haB hWidth
    hq hp hqres hroom
  · intro t ht
    cases t with
    | none => exact hqIso.lower_gap hIso
    | some t => exact (hqOther t (by simpa [holeTags] using ht)).lower_gap hIso
  · exact fun t ht => (hpS t ht).lower_gap hIso

end ContinuousRectangleTilings.ParticleBoundaryStages


