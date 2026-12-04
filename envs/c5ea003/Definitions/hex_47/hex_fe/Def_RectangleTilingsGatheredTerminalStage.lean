-- Prove2me | Definitions.hex_47.hex_fe.Def_RectangleTilingsGatheredTerminalStage
-- name    : RectangleTilingsGatheredTerminalStage
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:46:02.410486+00:00
-- url     : https://prove2.me/theorems/47fed9ff-788a-533f-8d74-dfcecf1eedad
-- title:
--   RectangleTilingsGatheredTerminalStage

import Mathlib.Data.List.GetD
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_45.hex_d6.Def_RectangleTilingsSparseProtectedPortClosure
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_a9.hex_3a.Def_RectangleTilingsParticleTransportStages
import Definitions.hex_dd.hex_6c.Def_RectangleTilingsParticleRestGaps
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-! A positive gathering movie immediately before a literal terminal cap. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open TypedParticle ParticleRestGaps

/-- Join an actual gathering movie to the fixed terminal cap. The
cap's protected holes retain their original absolute coordinates. -/
theorem exists_gatheredTerminalStage_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ M : ℕ, (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) →
      ∀ {a G t : ℕ} {base : Finset (Site 2)} {source middle target : Boundary a}
        {holes : Finset (Site 3)} {start : ℤ},
      C ≤ a → M ∣ G → PhaseMatched M middle target →
      PositiveBoundaryStage P base source middle ∅ start G →
      PositiveBoundaryStage P base target (Boundary.empty a) holes (start + (G : ℤ)) t →
      PositiveBoundaryStage P base source (Boundary.empty a) holes start (G + t) := by
  obtain ⟨C, hJoin⟩ := exists_positive_spanning_join_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a G t base source middle target holes start hSide hG hPhase hGather hCap
  have hFits (p : Site 2) (hp : p ∈ middle.anchors) := (hGather.outputFits p hp).1
  have h := hJoin M hM a middle target start G 0 hSide hFits hG (dvd_zero M) hPhase
  rw [spanningJoin_eq_joinRegion _ _ _ _ _ hFits, Nat.add_zero] at h
  have hStage : PositiveBoundaryStage P base source ((Boundary.empty a).shiftHeight G) holes start (G + t) := by
    simpa only [Finset.empty_union] using hGather.append hCap h
  apply ParticleTransportStages.PositiveBoundaryStage.of_agrees hStage
    ⟨rfl, fun _ _ => rfl⟩
  exact ⟨rfl, fun p hp => by simp [Boundary.empty, Boundary.shiftHeight] at hp⟩

/-- An empty-output terminal stage certifies the charge of its input
directly, even when a positive gather has been included in the stage. -/
theorem positiveTerminalStage_inventory_charge {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {a H : ℕ} (base : Finset (Site 2)) (S : Boundary a) (holes : Finset (Site 3)) (start : ℤ)
    (ha : Nat.ModEq (M : ℕ) a 1) (hStart : start ≡ 0 [ZMOD ((M : ℕ) : ℤ)])
    (hStage : PositiveBoundaryStage P base S (Boundary.empty a) holes start H) :
    Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
      finiteRegionCharge P (tailPrismCells start H base) - finiteRegionCharge P holes := by
  let whole := tailPrismCells start H base
  have hSub : holes ∪ S.prefix start ⊆ whole :=
    Finset.union_subset hStage.extraSubset (S.prefix_subset hStage.inputFits start)
  have hDisj : Disjoint holes (S.prefix start) := by
    simpa only [Boundary.empty_tail, Finset.union_empty] using hStage.extrasDisjoint
  have hTile : finiteRegionCharge P (whole \ (holes ∪ S.prefix start)) = 0 := by
    simpa only [stageRegion, Boundary.empty_tail, Finset.union_empty] using hStage.tile.charge_eq_zero
  have hc := finiteRegionCharge_sdiff_of_subset P whole (holes ∪ S.prefix start) hSub
  rw [hTile, finiteRegionCharge_union P _ _ hDisj] at hc
  have hEq := sub_eq_zero.mp hc.symm
  have hi := bottomPortBoundary_inventory_charge hP M hM S.anchors (SparseDetours.square a) S.height
    start ha hStart S rfl
  rw [hi]
  change finiteRegionCharge P (S.prefix start) = finiteRegionCharge P whole - finiteRegionCharge P holes
  rw [hEq]
  abel

end ContinuousRectangleTilings.ParticleBoundaryStages


