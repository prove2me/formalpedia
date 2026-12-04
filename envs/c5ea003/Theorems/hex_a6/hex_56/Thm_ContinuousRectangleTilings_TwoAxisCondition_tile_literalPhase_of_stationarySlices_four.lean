-- Prove2me | Theorems.hex_a6.hex_56.Thm_ContinuousRectangleTilings_TwoAxisCondition_tile_literalPhase_of_stationarySlices_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.tile_literalPhase_of_stationarySlices_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:22:39.303796+00:00
-- url     : https://prove2.me/theorems/a656725e-cf12-5b52-a04a-b5a39af459f9
-- title:
--   Positive literal phase from stationary slice tilings
-- statement:
--   Positive fillings of the charge-zero stationary slice complements yield a positive four-dimensional tiling of the actual phase strip outside its clipped old boxes and terminal ports. The old boxes have phase-aligned clipped cuts, and the terminal group is selected from the actual clip family by axis and residue.
-- source:
--   Lean project Theorems/RectangleTilingsActualStationaryPhaseStrip.lean, lines 14–144. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Assemble an exact four-dimensional phase from its actual projected
regions. The old movie products and the terminal clips keep their cells. -/

set_option autoImplicit false
set_option maxHeartbeats 4250000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.tile_literalPhase_of_stationarySlices_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι κ : Type} (I : Finset ι) (C : ι → HalfOpenLatticeBox 3)
    (A : HalfOpenLatticeBox 3) (movie : Fin 4) (axis : Fin 3)
    (time : ℤ) (height : ℕ) (hHeight : (M : ℕ) ∣ height)
    (start : ℤ) (n : ℕ)
    (hStart : A.lower axis ≤ start)
    (hFinish : start + ((n * (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis)
    (S : Finset κ) (clip : κ → PeriodicMovieClip M movie) :
    let target := movie.succAbove axis
    let finish := start + ((n * (M : ℕ) : ℕ) : ℤ)
    let ambient := extrudedBox movie time height A
    let lifted (p : ι) := extrudedBox movie time height (C p)
    let lower (p : ι) := max start ((lifted p).lower target)
    let upper (p : ι) := min finish ((lifted p).upper target)
    let projected (p : ι) := projectedLatticeBox (phaseNormalClip (lifted p) target start finish) target
    let removed := I.biUnion fun p => (C p).finsetCells
    let old := extrudedRegion movie time height removed
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]
    let terminal := group.biUnion (fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells)
    let z (k : ℕ) := start + ((k * (M : ℕ) : ℕ) : ℤ)
    let oldAt (k : ℕ) := I.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ upper p
    let terminalAt (k : ℕ) := group.filter fun p => (clip p).normalStart ≤ z k ∧
      z k < (clip p).normalStart + ((clip p).normalLength : ℤ)
    let free (k : ℕ) := (projectedLatticeBox ambient target).finsetCells \ (oldAt k).biUnion (fun p => (projected p).finsetCells)
    let ports (k : ℕ) := (terminalAt k).biUnion (fun p => (clip p).crossSection)
    (∀ p ∈ I, lower p ≡ start [ZMOD (M : ℤ)] ∧ upper p ≡ start [ZMOD (M : ℤ)]) →
    ((S : Set κ).PairwiseDisjoint fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) →
    finiteRegionCharge P (S.biUnion fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) = 0 →
    terminal ⊆ extrudedRegion movie time height (A.finsetCells \ removed) →
    (∀ k < n, finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target) (free k \ ports k) = 0 →
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P target) (free k \ ports k)) →
    FiniteRegionTiling P
      (extrudedRegion target start (n * (M : ℕ)) (projectedLatticeBox ambient target).finsetCells \
        ((old.filter fun u => start ≤ u target ∧ u target < finish) ∪ terminal)) := by sorry
