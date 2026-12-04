-- Prove2me | Theorems.hex_67.hex_de.Thm_ContinuousRectangleTilings_directionalRunWindow_geometry
-- name    : ContinuousRectangleTilings.directionalRunWindow_geometry
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:14:41.733233+00:00
-- url     : https://prove2.me/theorems/67deeff0-9e1c-558b-b2a5-196b79ed795b
-- title:
--   The literal movie window of an assigned run
-- statement:
--   For an admissible base run with sufficient ambient movie width, the extended assigned window contains both the original run and its event band, stays in the ambient box, and grows by at most the cap depths. It has the stipulated rear and front padding unless the corresponding run touches the outer face.
-- source:
--   Lean project Theorems/RectangleTilingsDirectionalRunWindows.lean, lines 18–106. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Exact movie windows for long runs and the cap that they touch. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.directionalRunWindow_geometry (ambient hole : HalfOpenLatticeBox 4) (movie normal : Fin 4)
    (hne : normal ≠ movie) (M minimum bound G bottom top padding : ℕ) (band : EventInterval)
    (hPhysical : DirectionalHoleAdmissible ambient hole movie M minimum bound G (.baseRun normal hne))
    (hWide : (bound : ℤ) < ambient.upper movie - ambient.lower movie)
    (hBand : ambient.lower movie + (bottom : ℤ) ≤ band.lower ∧ band.upper ≤ ambient.upper movie - (top : ℤ))
    (hLow : if hole.lower movie = ambient.lower movie then band.lower = ambient.lower movie + (bottom : ℤ)
      else band.lower + (padding : ℤ) ≤ hole.lower movie)
    (hUp : if hole.upper movie = ambient.upper movie then band.upper = ambient.upper movie - (top : ℤ)
      else hole.upper movie + (padding : ℤ) ≤ band.upper) :
    let start := directionalRunWindowLower ambient hole movie band
    let finish := directionalRunWindowUpper ambient hole movie band
    ambient.lower movie ≤ start ∧ start ≤ hole.lower movie ∧ hole.upper movie ≤ finish ∧ finish ≤ ambient.upper movie ∧
    start ≤ band.lower ∧ band.upper ≤ finish ∧ finish - start ≤ ((band.width + bottom + top : ℕ) : ℤ) ∧
    (if hole.upper movie = ambient.upper movie then
      start + (padding : ℤ) ≤ hole.lower movie ∧ finish = hole.upper movie
    else
      (start = hole.lower movie ∨ start + (padding : ℤ) ≤ hole.lower movie) ∧
      hole.upper movie + (padding : ℤ) ≤ finish) := by sorry
