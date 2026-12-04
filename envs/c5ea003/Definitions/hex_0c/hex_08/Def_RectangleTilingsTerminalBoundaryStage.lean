-- Prove2me | Definitions.hex_0c.hex_08.Def_RectangleTilingsTerminalBoundaryStage
-- name    : RectangleTilingsTerminalBoundaryStage
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:32:13.707479+00:00
-- url     : https://prove2.me/theorems/0c086ba3-5a54-5f8d-b933-364c1a5be575
-- title:
--   RectangleTilingsTerminalBoundaryStage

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
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Definitions.hex_22.hex_e9.Def_RectangleTilingsTerminalCapFromPorts
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# The terminal cap as a positive boundary stage

The cap consumes the actual macro-square input, preserves the original
top-hole set, and finishes with an empty boundary.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ParticleBoundaryStages SparseDetours TypedParticle





/-- With the literal cap interval fixed, an exact macro-square input
and the cap filling give a positive boundary stage ending empty. -/
theorem terminalBoundaryStage_of_terminalCap {P : Finset (Box 3)} {a height : ℕ}
    (B : HalfOpenLatticeBox 2) (start : ℤ) (S : Boundary a) (input holes : Finset (Site 3))
    (hFits : S.Fits B.finsetCells height) (hPrefix : S.prefix start = input)
    (hHoles : holes ⊆ tailPrismCells start height B.finsetCells) (hSep : Disjoint input holes)
    (hTile : FiniteRegionTiling P (tailPrismCells start height B.finsetCells \ (input ∪ holes))) :
    PositiveBoundaryStage P B.finsetCells S (Boundary.empty a) holes start height := by
  refine ⟨hFits, by simp [Boundary.Fits, Boundary.empty], hHoles, ?_, ?_, ?_⟩
  · simp [Boundary.empty_tail]
  · simpa only [Boundary.empty_tail, Finset.union_empty, hPrefix] using hSep.symm
  · simpa only [stageRegion, Boundary.empty_tail, Finset.union_empty, hPrefix,
      Finset.union_comm holes input] using hTile



end ContinuousRectangleTilings


