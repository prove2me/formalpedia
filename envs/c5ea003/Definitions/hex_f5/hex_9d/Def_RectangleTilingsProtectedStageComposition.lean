-- Prove2me | Definitions.hex_f5.hex_9d.Def_RectangleTilingsProtectedStageComposition
-- name    : RectangleTilingsProtectedStageComposition
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:32:05.115911+00:00
-- url     : https://prove2.me/theorems/f59d5a2d-05ba-54fc-96bd-09f9fb2a2a91
-- title:
--   RectangleTilingsProtectedStageComposition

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
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_dd.hex_6c.Def_RectangleTilingsParticleRestGaps
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Closing a protected stage schedule

The lower movie and terminal cap join through phase-matched prefixes and
tails. The only remaining holes are the actual protected port regions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

/-- The terminal stage may have its prescribed nonperiodic height.
Its positive join uses the preceding period-aligned height. -/
theorem exists_finalize_boundarySchedule_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (a : ℕ) (base : Finset (Site 2)) (start : ℤ) (H capHeight : ℕ)
        (S T : Boundary a) (lowerHoles topHoles : Finset (Site 3)),
      C ≤ a → M ∣ H → PhaseMatched M S T →
      PositiveBoundaryStage P base (Boundary.empty a) S lowerHoles start H →
      PositiveBoundaryStage P base T (Boundary.empty a) topHoles (start + (H : ℤ)) capHeight →
      FiniteRegionTiling P (tailPrismCells start (H + capHeight) base \ (lowerHoles ∪ topHoles)) := by
  obtain ⟨C, hfill⟩ := ParticleRestGaps.exists_positive_spanning_join_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a base start H capHeight S T lowerHoles topHoles ha hH hphase hLower hTop
  have hbefore (p : Site 2) (hp : p ∈ S.anchors) := (hLower.outputFits p hp).1
  have hj := hfill M hM a S T start H 0 ha hbefore hH (dvd_zero M) hphase
  rw [ParticleRestGaps.spanningJoin_eq_joinRegion _ _ _ _ _ hbefore, Nat.add_zero] at hj
  have h := (hLower.append hTop hj).tile
  simpa [stageRegion, Boundary.prefix, Boundary.empty, Boundary.tail, Boundary.shiftHeight] using h



end ContinuousRectangleTilings.ParticleBoundaryStages


