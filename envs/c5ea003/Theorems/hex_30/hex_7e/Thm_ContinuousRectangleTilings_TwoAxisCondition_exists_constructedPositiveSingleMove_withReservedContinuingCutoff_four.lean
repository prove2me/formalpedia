-- Prove2me | Theorems.hex_30.hex_7e.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_constructedPositiveSingleMove_withReservedContinuingCutoff_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_constructedPositiveSingleMove_withReservedContinuingCutoff_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:21:12.767908+00:00
-- url     : https://prove2.me/theorems/307eb138-f08d-5cb2-a45b-8614c9dda607
-- title:
--   Positive single move with reserved continuing rods
-- statement:
--   Construct a positive time slab for a single move between a periodic source clip and its translate, with continuing rods kept in their original cells. The period cutoff fixes both the move parameters and a common periodic grid. Subject to separation and a positive projected wrapper fill, the completed slab omits exactly the physical region, the continuing rods and the two connector clips.
-- source:
--   Lean project Theorems/RectangleTilingsReservedContinuingSingleMoveCutoff.lean, lines 15–187. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Choose the actual padded continuing rods before constructing the
native wrapper. The same rods are used in the final unary move. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_constructedPositiveSingleMove_withReservedContinuingCutoff_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum C : ℕ, 0 < minimum ∧ 0 < C ∧ C ≤ (M : ℕ) ∧
    ∀ bound rawBound : ℕ, ∃ gap depth mesh : Fin 3 → ℕ, ∃ gridMesh : ℕ,
    (∀ i, 0 < mesh i) ∧ 0 < gridMesh ∧ (M : ℕ) ∣ gridMesh ∧
    (∀ i, mesh i ≤ gridMesh ∧ twoWindowGridPhaseWidth M bound (depth i) ≤ gridMesh) ∧
    ∀ {r : CollectorPhaseGroup M} {pad : ℕ} (A : HalfOpenLatticeBox 3)
      (window : SelectedLiteralPhaseWindow A r pad) (time : ℤ) (height : ℕ)
      (source : PeriodicMovieClip M movie) (shift : Site 3) (before after : ℕ) (residue : Site 3),
    let axis := r.1
    let sourceFoot := fun b : Bool => if b then source.footprint.translate shift else source.footprint
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let clip := fun b : Bool => if b then R else L
    let e := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis)
    let plane := phaseLateralBox A axis f
    C ≤ height → mesh axis ≤ height → (M : ℕ) ∣ height →
    (∀ j, A.lower j ≤ A.upper j) → source.phaseGroup = r →
    (∀ j, (M : ℤ) ∣ shift j) → shift source.normal = 0 → (M : ℕ) ∣ before + after →
    before + after + gap axis ≤ height →
    (minimum ≤ before ∧ before ≤ bound) → (minimum ≤ after ∧ after ≤ bound) →
    (∀ j ≠ source.normal, (minimum : ℤ) ≤ source.footprint.upper j - source.footprint.lower j ∧
      source.footprint.upper j - source.footprint.lower j ≤ (bound : ℤ)) →
    (∀ j ≠ source.normal, A.lower j + (depth axis : ℤ) ≤ source.footprint.lower j ∧
      source.footprint.upper j + (depth axis : ℤ) ≤ A.upper j) →
    (∀ j ≠ source.normal, A.lower j + (depth axis : ℤ) ≤ (source.footprint.translate shift).lower j ∧
      (source.footprint.translate shift).upper j + (depth axis : ℤ) ≤ A.upper j) →
    (∀ b, (sourceFoot b).IsNestedIn A) →
    (∀ b, (clip b).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))) →
    (∀ j ≠ axis, (gridMesh : ℤ) ≤ A.upper j - A.lower j) →
    ∃ planePhase : Site 2, ∃ basePhase : Site 3,
    (∀ j : Fin 2, basePhase (axis.succAbove (f j)) = planePhase j) ∧
    (∀ j ≠ axis, 0 ≤ basePhase j ∧ basePhase j < (gridMesh : ℤ) ∧ basePhase j ≡ residue j [ZMOD (M : ℤ)]) ∧
    (∀ b : Bool, ∀ j ≠ axis, ∀ cut,
      cut ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh →
      cut ≤ (sourceFoot b).lower j - (depth axis : ℤ) ∨ (sourceFoot b).upper j + (depth axis : ℤ) ≤ cut) ∧
    let growth := C + 2 * gridMesh
    ∀ {ρ : Type} (J : Finset ρ) (rawRod : ρ → HalfOpenLatticeBox 3) (own helper : ρ → Fin 3),
    let raw := J.biUnion fun p => (rawRod p).finsetCells
    (∀ p ∈ J, (rawRod p).IsNestedIn A) →
    (∀ p ∈ J, ∀ j, (C : ℤ) ≤ (rawRod p).upper j - (rawRod p).lower j) →
    (∀ p ∈ J, (M : ℤ) ∣ (rawRod p).upper (own p) - (rawRod p).lower (own p)) →
    (∀ p ∈ J, ∀ j ≠ own p, (rawRod p).upper j - (rawRod p).lower j ≤ (rawBound : ℤ)) →
    (∀ p ∈ J, helper p ≠ own p ∧ helper p ≠ axis ∧
      A.lower (helper p) < (rawRod p).lower (helper p) ∧ (rawRod p).upper (helper p) < A.upper (helper p)) →
    (∀ p ∈ J, ∀ j ≠ axis, A.lower j < (rawRod p).lower j ∨ (rawRod p).upper j < A.upper j) →
    (∀ p ∈ J, ∀ j ≠ axis,
      ((rawRod p).lower j = A.lower j ∨ ((C + 3 * gridMesh : ℕ) : ℤ) ≤ (rawRod p).lower j - A.lower j) ∧
      ((rawRod p).upper j = A.upper j ∨ ((C + 3 * gridMesh : ℕ) : ℤ) ≤ A.upper j - (rawRod p).upper j)) →
    (∀ p ∈ J, (rawRod p).lower axis < window.finish ∧ window.start < (rawRod p).upper axis) →
    (∀ p ∈ J, (rawRod p).lower axis ≤ window.start ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ (rawRod p).lower axis - window.start) →
    (∀ p ∈ J, window.finish ≤ (rawRod p).upper axis ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ window.finish - (rawRod p).upper axis) →
    ((J : Set ρ).Pairwise fun p q => (rawRod p).SeparatedBy (rawRod q) ((1 + growth + growth : ℕ) : ℤ)) →
    (∀ p ∈ J, (rawRod p).SeparatedBy source.footprint ((1 + growth : ℕ) : ℤ) ∧
      (rawRod p).SeparatedBy (source.footprint.translate shift) ((1 + growth : ℕ) : ℤ)) →
    ∃ E : ρ → HalfOpenLatticeBox 3,
      (∀ p ∈ J, (rawRod p).IsNestedIn (E p) ∧ (E p).IsNestedIn A ∧
        max window.start ((E p).lower axis) ≡ window.start [ZMOD (M : ℤ)] ∧
        min window.finish ((E p).upper axis) ≡ window.start [ZMOD (M : ℤ)] ∧
        ((E p).lower axis < window.start → (E p).lower axis = (rawRod p).lower axis) ∧
        (window.finish < (E p).upper axis → (E p).upper axis = (rawRod p).upper axis) ∧
        (M : ℤ) ∣ (E p).upper (helper p) - (E p).lower (helper p)) ∧
      (∀ p ∈ J, ∀ j,
        (rawRod p).lower j - (E p).lower j < (growth : ℤ) ∧ (E p).upper j - (rawRod p).upper j < (growth : ℤ)) ∧
      (∀ p ∈ J, ∀ j ≠ axis,
        (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh ∧
        (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh ∧
        (A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) ∧
      (∀ p ∈ J, ∀ j ≠ own p, (E p).upper j - (E p).lower j ≤ ((rawBound + growth + growth : ℕ) : ℤ)) ∧
      ((J : Set ρ).Pairwise fun p q => (E p).SeparatedBy (E q) 1) ∧
      (∀ p ∈ J, (E p).SeparatedBy source.footprint 1 ∧ (E p).SeparatedBy (source.footprint.translate shift) 1) ∧
      raw ⊆ (J.biUnion fun p => (E p).finsetCells) ∧
      FiniteRegionTiling P (extrudedRegion movie time height ((J.biUnion fun p => (E p).finsetCells) \ raw)) ∧
      (∀ {ι : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3) (physical : Finset (Site 3)),
      let middle := I.biUnion fun p => (W p).finsetCells
      let wrapper := phaseCapCells A axis window.start window.finish ∪ middle
      let ambient := tailPrismBox time height plane
      let native := fun p => tailPrismBox time height (phaseLateralBox (W p) axis f)
      let z := fun k : ℕ => window.start + ((k * (M : ℕ) : ℕ) : ℤ)
      let activeW := fun k => I.filter fun p => (W p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper axis
      let padded := J.biUnion fun p => (E p).finsetCells
      (∀ p ∈ I, (W p).IsNestedIn (A.axisSlab axis window.start window.finish) ∧
        (W p).lower axis ≡ window.start [ZMOD (M : ℤ)] ∧ (W p).upper axis ≡ window.start [ZMOD (M : ℤ)]) →
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
      physical ⊆ wrapper → physical ⊆ A.finsetCells →
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
      (∀ p ∈ I, ∀ j ≠ axis,
        (W p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh ∧
        (W p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh) →
      (∀ b p, p ∈ I → (sourceFoot b).SeparatedBy (W p) 1) →
      (∀ k < window.n, RegionPathConnected LatticeUnitAdjacent
        (ambient.cells \ (((activeW k).biUnion fun p => (native p).finsetCells) : Set (Site 3)))) →
      (∀ k < window.n, (ambient.finsetCells \ (activeW k).biUnion (fun p => (native p).finsetCells)).Nonempty) →
      (∀ p ∈ J, ∀ q ∈ I, (E p).SeparatedBy (W q) 1) →
      Disjoint physical padded →
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ padded) →
      FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \ (L.movieCells ∪ R.movieCells))) := by sorry
