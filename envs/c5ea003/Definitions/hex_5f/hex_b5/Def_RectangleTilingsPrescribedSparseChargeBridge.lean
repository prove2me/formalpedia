-- Prove2me | Definitions.hex_5f.hex_b5.Def_RectangleTilingsPrescribedSparseChargeBridge
-- name    : RectangleTilingsPrescribedSparseChargeBridge
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:44:39.2171+00:00
-- url     : https://prove2.me/theorems/5fb5d7fd-342c-5cf3-a9f2-9ba3077708b3
-- title:
--   RectangleTilingsPrescribedSparseChargeBridge

import Mathlib.Data.Multiset.Powerset
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_51.hex_0f.Def_RectangleTilingsSparseInventoryTraces
import Definitions.hex_c4.hex_24.Def_RectangleTilingsSparseRelationRealization
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedRelationLayout
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Equal-charge sparse endpoints with a prescribed literal destination. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.SparseRelationRealization

open TypedParticle ParticleBoundaryStages SparseDetours SparseContextTransport
open RealizedParticleReplacement ProtectedRelationLayout

def chargeBridgeWidth (Q a M g : ℕ) : ℕ :=
  max (relationWidth Q a M g) (transportWidth (M ^ 2) Q a M (relationGap Q a M g) g)

private theorem empty_append_agrees {a : ℕ} (A : Boundary a)
    (h : Disjoint (Boundary.empty a).footprints A.footprints) :
    ((Boundary.empty a).append A h).Agrees A := by
  refine ⟨?_, fun p _ => ?_⟩
  · simp [Boundary.append, Boundary.empty]
  · simp [Boundary.append, Boundary.empty]

/-- The finite presentation gives a bounded movie, and the final
original-grid transport reaches the supplied physical anchors and types. -/
theorem exists_prescribed_sparseChargeBridge_uniform_motion_threshold
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∃ C : ℕ, 0 < C ∧ D ≤ C ∧ ∀ N : ℕ, ∃ L Q : ℕ, ∀ (a g : ℕ) (_ha : 0 < a)
        (base : HalfOpenLatticeBox 2) (source target : Boundary a),
      D ≤ (M : ℕ) → C ≤ a → Nat.ModEq (M : ℕ) a 1 → 6 * C ≤ g →
      source.anchors.card ≤ N → target.anchors.card ≤ N →
      IsSparse M base (relationGap Q a (M : ℕ) g) g source →
      IsSparse M base (relationGap Q a (M : ℕ) g) g target →
      Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (source.inventory M)) =
        Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (target.inventory M)) →
      (∀ j, (chargeBridgeWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      ∀ start : ℤ, ∃ (H : ℕ) (U : Boundary a),
        PositiveBoundaryStage P base.finsetCells source U ∅ start H ∧
        PhaseMatched (M : ℕ) U target ∧ U.inventory M = target.inventory M ∧
        (M : ℕ) ∣ H ∧ 0 < H ∧
        H ≤ 4 * (M : ℕ) + L * (88 * (M : ℕ) ^ 3 + 4 * (M : ℕ)) + 40 * Q * (M : ℕ) := by
  obtain ⟨D₀, hD₀, hMovie⟩ := exists_equal_charge_movie_uniform_motion_threshold hP
  obtain ⟨Ct, _, hTransport⟩ := exists_boundary_transport_uniform_threshold hP
  obtain ⟨Cj, hJoin⟩ := exists_append_matched_uniform_threshold hP
  let D := max D₀ Ct
  have hD : 0 < D := hD₀.trans_le (le_max_left _ _)
  have hd₀ : D₀ ≤ D := le_max_left _ _
  have hdt : Ct ≤ D := le_max_right _ _
  refine ⟨D, hD, fun M hM => ?_⟩
  obtain ⟨C₀, hC₀, hdC₀, hMovie⟩ := hMovie M hM
  let C := max (max C₀ Ct) Cj
  have h0C : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have htC : Ct ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hjC : Cj ≤ C := le_max_right _ _
  have hdC : D ≤ C := max_le (hdC₀.trans h0C) htC
  refine ⟨C, hC₀.trans_le h0C, hdC, fun N => ?_⟩
  obtain ⟨L, Q, hMovie⟩ := hMovie N
  refine ⟨L, Q, ?_⟩
  intro a g ha base source target hDM hCa hPhase hg hSrc hDst hs ht hCharge hBase start
  let S := relationGap Q a (M : ℕ) g
  have hJ : (target.inventory M).card ≤ N := by rw [inventory_card]; exact hDst
  have hb (j : Fin 2) : (relationWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hBase j)
  obtain ⟨middle, hmiddle, hMidSparse, hMidCount, hStage⟩ :=
    hMovie a g ha base source (target.inventory M) (hd₀.trans hDM) (h0C.trans hCa) hPhase
      ((Nat.mul_le_mul_left _ h0C).trans hg) hSrc hJ hs hCharge hb
  obtain ⟨H, U, hU, hUM, hUI, hH, hHpos, hBound⟩ := hStage start
  by_cases hEmpty : middle.anchors = ∅
  · have hcard := congrArg Multiset.card hmiddle
    rw [inventory_card, inventory_card, hEmpty, Finset.card_empty] at hcard
    have htEmpty : target.anchors = ∅ := Finset.card_eq_zero.mp hcard.symm
    have he : middle.Agrees target := ⟨hEmpty.trans htEmpty.symm, fun p hp => by simp [hEmpty] at hp⟩
    exact ⟨H, U, hU, hUM.trans (he.phaseMatched _), hUI, hH, hHpos, by omega⟩
  · let fixed := Boundary.empty a
    have hFA : Disjoint fixed.footprints middle.footprints := by simp [fixed, Boundary.empty_footprints]
    have hFB : Disjoint fixed.footprints target.footprints := by simp [fixed, Boundary.empty_footprints]
    have hIso : isolation ((M : ℕ) ^ 2 + Q) (M : ℕ) a a g ≤ (S : ℤ) := by
      rw [Nat.add_comm]
      exact (relationGap_spec Q a (M : ℕ) g).2.2
    have htBase (j : Fin 2) :
        (transportWidth ((M : ℕ) ^ 2) Q a (M : ℕ) S g : ℤ) ≤ base.upper j - base.lower j :=
      (Int.ofNat_le.mpr (le_max_right _ _)).trans (hBase j)
    have hCount : 0 < middle.anchors.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
    obtain ⟨V, hV, hVt, _, hKbound⟩ := hTransport M hM a S g ((M : ℕ) ^ 2) Q ha
      base fixed middle target hFA hFB (hdt.trans hDM) (htC.trans hCa)
      ((Nat.mul_le_mul_left _ htC).trans hg) (relationGap_spec Q a (M : ℕ) g).1 hIso
      (by simp [fixed, Boundary.empty]) hMidCount hMidSparse.separated ht.separated
      (by simp [fixed, Boundary.empty]) (by simp [fixed, Boundary.empty])
      hMidSparse.margin ht.margin (by simp [fixed, Boundary.empty]) (by simp [fixed, Boundary.empty])
      (by simp [fixed, Boundary.empty]) hMidSparse.height ht.height hmiddle hCount htBase
      (start + (H : ℤ))
    let K := (2 * middle.anchors.card) * (20 * (M : ℕ))
    have hK : (M : ℕ) ∣ K := by
      dsimp [K]
      exact dvd_mul_of_dvd_right (dvd_mul_left (M : ℕ) 20) _
    have hUV : PhaseMatched (M : ℕ) U (fixed.append middle hFA) :=
      hUM.trans (phase_symm ((empty_append_agrees middle hFA).phaseMatched _))
    have hPositive := hJoin (M : ℕ) hM (hjC.trans hCa) hH hU hV hUV
    have hp : PhaseMatched (M : ℕ) (V.shiftHeight H) target :=
      (hVt.trans ((empty_append_agrees target hFB).phaseMatched _)).shiftHeight_left hH
    exact ⟨H + K, V.shiftHeight H, hPositive, hp, phase_inventory_eq M hp, dvd_add hH hK,
      by omega, Nat.add_le_add hBound hKbound⟩

end ContinuousRectangleTilings.SparseRelationRealization


