-- Prove2me | Definitions.hex_4f.hex_66.Def_RectangleTilingsGatheredPortClosure
-- name    : RectangleTilingsGatheredPortClosure
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:46:45.558485+00:00
-- url     : https://prove2.me/theorems/4f66dd85-5f22-5d2e-85c1-21739118bf9e
-- title:
--   RectangleTilingsGatheredPortClosure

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
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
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
import Mathlib.Data.List.GetD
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
import Definitions.hex_02.hex_4c.Def_RectangleTilingsTerminalCapThree
import Definitions.hex_47.hex_fe.Def_RectangleTilingsGatheredTerminalStage
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c4.hex_24.Def_RectangleTilingsSparseRelationRealization
import Definitions.hex_45.hex_d6.Def_RectangleTilingsSparseProtectedPortClosure
import Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_5f.hex_b5.Def_RectangleTilingsPrescribedSparseChargeBridge
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Complete the bridge, terminal gather, and literal cap in one region. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings.SparseRelationRealization

open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseContextTransport

/-- The literal cap may start from dense packets. A gather whose output
matches those packets makes the sparse demand for the complete lower
movie. The bridge occupies its prescribed interval below that gather. -/
theorem exists_fill_of_phaseMatched_lower_and_gathered_cap {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∃ C : ℕ, 0 < C ∧ D ≤ C ∧ ∀ N : ℕ, ∃ L Q : ℕ, ∀ (a g : ℕ) (_ha : 0 < a)
        (base : HalfOpenLatticeBox 2) (physical parked target gatherIn mid capIn : Boundary a)
        (start : ℤ) (H offset before G t : ℕ) (lowerHoles topHoles : Finset (Site 3)),
      D ≤ (M : ℕ) → C ≤ a → Nat.ModEq (M : ℕ) a 1 → 6 * C ≤ g →
      parked.anchors.card ≤ N → target.anchors.card ≤ N →
      IsSparse M base (relationGap Q a (M : ℕ) g) g parked →
      IsSparse M base (relationGap Q a (M : ℕ) g) g target →
      (∀ j, (chargeBridgeWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      start ≡ 0 [ZMOD ((M : ℕ) : ℤ)] →
      (M : ℕ) ∣ H → (M : ℕ) ∣ offset → (M : ℕ) ∣ before → (M : ℕ) ∣ G →
      H + (4 * (M : ℕ) + L * (88 * (M : ℕ) ^ 3 + 4 * (M : ℕ)) + 40 * Q * (M : ℕ)) ≤ before →
      PhaseMatched (M : ℕ) physical parked →
      PositiveBoundaryStage P base.finsetCells (Boundary.empty a) (physical.shiftHeight offset) lowerHoles start H →
      PhaseMatched (M : ℕ) target gatherIn →
      PositiveBoundaryStage P base.finsetCells gatherIn mid ∅ (start + (before : ℤ)) G →
      PhaseMatched (M : ℕ) mid capIn →
      PositiveBoundaryStage P base.finsetCells capIn (Boundary.empty a) topHoles
        (start + ((before + G : ℕ) : ℤ)) t →
      finiteRegionCharge P (tailPrismCells start (before + G + t) base.finsetCells \
        (lowerHoles ∪ topHoles)) = 0 →
      FiniteRegionTiling P (tailPrismCells start (before + G + t) base.finsetCells \
        (lowerHoles ∪ topHoles)) := by
  obtain ⟨D, hD, hClosure⟩ := exists_fill_of_phaseMatched_sparse_port_endpoints hP
  obtain ⟨Cj, hJoin⟩ := exists_gatheredTerminalStage_uniform_threshold hP
  refine ⟨D, hD, fun M hM => ?_⟩
  obtain ⟨Cb, hCb, hDB, hFill⟩ := hClosure M hM
  let C := max Cb Cj
  have hb : Cb ≤ C := le_max_left _ _
  have hj : Cj ≤ C := le_max_right _ _
  refine ⟨C, hCb.trans_le hb, hDB.trans hb, fun N => ?_⟩
  obtain ⟨L, Q, hFill⟩ := hFill N
  refine ⟨L, Q, ?_⟩
  intro a g ha base physical parked target gatherIn mid capIn start H offset before G t lowerHoles topHoles
    hDM hCa hPhase hg hCount hTarget hSparse hDest hWide hStart hH ho hBefore hG hTime
    hPhysical hLower hTargetIn hGather hm hTop hZero
  have hTop' : PositiveBoundaryStage P base.finsetCells capIn (Boundary.empty a) topHoles
      (start + (before : ℤ) + (G : ℤ)) t := by simpa only [Nat.cast_add, add_assoc] using hTop
  have hCombined := hJoin M hM (hj.trans hCa) hG hm hGather hTop'
  have hStartCap : start + (before : ℤ) ≡ 0 [ZMOD ((M : ℕ) : ℤ)] := by
    have hdiv : ((M : ℕ) : ℤ) ∣ (before : ℤ) := by exact_mod_cast hBefore
    simpa only [add_zero] using hStart.add (Int.modEq_zero_iff_dvd.mpr hdiv)
  have hOrder (j : Fin 2) : base.lower j ≤ base.upper j :=
    sub_nonneg.mp ((Int.natCast_nonneg _).trans (hWide j))
  have hCharge := positiveTerminalStage_inventory_charge hP M hM _ gatherIn topHoles _
    hPhase hStartCap hCombined
  rw [hP.terminalCap_charge_eq_whole_three M hM base hOrder start before (G + t) hBefore] at hCharge
  have hTiling := hFill a g ha base physical parked target gatherIn start H offset before (G + t) lowerHoles topHoles
    hDM (hb.trans hCa) hPhase ((Nat.mul_le_mul_left 6 hb).trans hg) hCount hTarget hSparse hDest
    hWide hStart hH ho hBefore hTime hPhysical hTargetIn hLower hCombined hCharge
    (by simpa only [← Nat.add_assoc] using hZero)
  simpa only [← Nat.add_assoc] using hTiling



end ContinuousRectangleTilings.SparseRelationRealization


