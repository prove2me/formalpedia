-- Prove2me | Theorems.hex_0e.hex_11.Thm_ContinuousRectangleTilings_PeriodicMovieClip_singleMove_movieFirstEndpoints
-- name    : ContinuousRectangleTilings.PeriodicMovieClip.singleMove_movieFirstEndpoints
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:14:27.904577+00:00
-- url     : https://prove2.me/theorems/0e11b248-4f4f-5900-bf72-d27e77f0b2a6
-- title:
--   Time-first coordinates for the endpoints of a single move
-- statement:
--   Place a source clip at the beginning of a time interval and its translated counterpart at the end. If their length bounds, time gap and lateral depth bounds hold, then in the base coordinates with time first the two endpoint boxes are separated by the prescribed gap. Each fits the interval and has the required widths, time margins or contacts, and lateral depth.
-- source:
--   Lean project Theorems/RectangleTilingsSingleMoveMovieFirstEndpoints.lean, lines 16–98.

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read the actual input and translated output cut boxes in the
movie-first chart. The two time contacts and their guaranteed gap
follow from the literal slot length. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

section
namespace ContinuousRectangleTilings.PeriodicMovieClip
end ContinuousRectangleTilings.PeriodicMovieClip
open ContinuousRectangleTilings
open ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

theorem ContinuousRectangleTilings.PeriodicMovieClip.singleMove_movieFirstEndpoints (source : PeriodicMovieClip M movie)
    (shift : Site 3) (A : HalfOpenLatticeBox 3) (time : ℤ) (height before after : ℕ)
    (minimum bound gap depth : ℕ)
    (hTime : before + after + gap ≤ height)
    (hBefore : minimum ≤ before ∧ before ≤ bound)
    (hAfter : minimum ≤ after ∧ after ≤ bound)
    (hWidth : ∀ j ≠ source.normal, (minimum : ℤ) ≤ source.footprint.upper j - source.footprint.lower j ∧
      source.footprint.upper j - source.footprint.lower j ≤ (bound : ℤ))
    (hMargin : ∀ j ≠ source.normal,
      A.lower j + (depth : ℤ) ≤ source.footprint.lower j ∧
      source.footprint.upper j + (depth : ℤ) ≤ A.upper j)
    (hMoved : ∀ j ≠ source.normal,
      A.lower j + (depth : ℤ) ≤ (source.footprint.translate shift).lower j ∧
      (source.footprint.translate shift).upper j + (depth : ℤ) ≤ A.upper j) :
    let axis := source.normal
    let e := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis)
    let B := phaseLateralBox A axis f
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let input := (projectedLatticeBox L.box source.axis).reindex e
    let output := (projectedLatticeBox R.box source.axis).reindex e
    input.SeparatedBy output (gap : ℤ) ∧
    ∀ b : Bool, let H := if b then output else input
      (time ≤ H.lower 0 ∧ H.lower 0 ≤ H.upper 0 ∧ H.upper 0 ≤ time + (height : ℤ)) ∧
      (∀ j, (minimum : ℤ) ≤ H.upper j - H.lower j ∧ H.upper j - H.lower j ≤ (bound : ℤ)) ∧
      ((H.lower 0 = time ∨ (gap : ℤ) ≤ H.lower 0 - time) ∧
        (H.upper 0 = time + (height : ℤ) ∨ (gap : ℤ) ≤ time + (height : ℤ) - H.upper 0)) ∧
      ∀ j : Fin 2, B.lower j + (depth : ℤ) ≤ H.lower j.succ ∧
        H.upper j.succ + (depth : ℤ) ≤ B.upper j := by sorry
