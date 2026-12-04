-- Prove2me | Definitions.hex_d1.hex_32.Def_RectangleTilingsParticleStationaryStages
-- name    : RectangleTilingsParticleStationaryStages
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:31:58.807486+00:00
-- url     : https://prove2.me/theorems/d132bcd5-3e7c-5e2a-9f29-80362ea0ed56
-- title:
--   RectangleTilingsParticleStationaryStages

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
import Definitions.hex_2b.hex_5a.Def_RectangleTilingsTileReplacementStages
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_dd.hex_6c.Def_RectangleTilingsParticleRestGaps
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Literal identity stages and canonical type changes at joins. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open SparseDetours SparseDetourStages







/-- An identity stage retains all literal occupied columns. A periodic
join can then use any congruent positive type representatives. -/
theorem exists_sparseIdentityStage_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (a : ℕ) (base : HalfOpenLatticeBox 2) (S : Boundary a) (start : ℤ) (H : ℕ),
      StationaryGeometry C base S.anchors (square a) →
      S.Fits base.finsetCells H → M ∣ H →
      PositiveBoundaryStage P base.finsetCells S S ∅ start H := by
  obtain ⟨C, hC, hfill⟩ := hP.exists_periodicPuncturedBackground_uniform_threshold_three
  refine ⟨C, hC, ?_⟩
  intro M hM a base S start H hG hS hH
  have htile := hfill M hM base S.anchors (square a) hG.baseThick hG.nested hG.thick
    hG.lowerGap hG.upperGap hG.separated start H hH
  refine ⟨hS, hS, by simp, S.prefix_tail_disjoint start H, by simp, ?_⟩
  unfold stageRegion
  rw [Finset.empty_union, S.reserves_of_stationary start H (fun p hp => (hS p hp).1),
    ← ParticleRestGaps.tailPrismCells_sdiff]
  exact htile

end ContinuousRectangleTilings.ParticleBoundaryStages


