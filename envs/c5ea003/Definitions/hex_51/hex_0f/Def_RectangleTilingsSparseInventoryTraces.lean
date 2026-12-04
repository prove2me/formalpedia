-- Prove2me | Definitions.hex_51.hex_0f.Def_RectangleTilingsSparseInventoryTraces
-- name    : RectangleTilingsSparseInventoryTraces
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:44:07.122525+00:00
-- url     : https://prove2.me/theorems/510f0b6c-c17b-5013-8768-62a25d0fc969
-- title:
--   RectangleTilingsSparseInventoryTraces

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
import Definitions.hex_c8.hex_53.Def_RectangleTilingsParticleTraceBounds
import Definitions.hex_47.hex_78.Def_RectangleTilingsSparseInventoryMovies
import Definitions.hex_c4.hex_24.Def_RectangleTilingsSparseRelationRealization
import Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedRelationLayout
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_d1.hex_32.Def_RectangleTilingsParticleStationaryStages
import Definitions.hex_dd.hex_6c.Def_RectangleTilingsParticleRestGaps
import Definitions.hex_79.hex_b2.Def_RectangleTilingsDenseContextMovies
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Positive geometric realization of complete finite inventory traces. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.SparseRelationRealization
open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages DenseDispersalPlan
open ProtectedRelationLayout RealizedParticleReplacement SparseContextTransport
open scoped Classical

def TraceMovie (palette : Finset (Box 3)) (M : ℕ+) {a : ℕ}
    (base : HalfOpenLatticeBox 2) (source target : Boundary a) (J : Inventory M) (n : ℕ) : Prop :=
  ∀ start : ℤ, ∃ (H : ℕ) (U : Boundary a),
    PositiveBoundaryStage palette base.finsetCells source U ∅ start H ∧
    PhaseMatched (M : ℕ) U target ∧ U.inventory M = J ∧
    (M : ℕ) ∣ H ∧ 0 < H ∧ H ≤ 4 * (M : ℕ) + n * (88 * (M : ℕ) ^ 3 + 4 * (M : ℕ))

theorem relationWidth_baseThick (M : ℕ+) (Q a g C : ℕ) (hCa : C ≤ a)
    (base : HalfOpenLatticeBox 2)
    (hbase : ∀ j, (relationWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) :
    ∀ j, (C : ℤ) ≤ base.upper j - base.lower j := by
  have hroom := transportWidth_room Q ((M : ℕ) ^ 2) a (M : ℕ)
    (relationGap Q a (M : ℕ) g) g
  have hr := reach_nonneg (Q + (M : ℕ) ^ 2) (M : ℕ) a a g M.pos
  have hw : (transportWidth Q ((M : ℕ) ^ 2) a (M : ℕ) (relationGap Q a (M : ℕ) g) g : ℤ) ≤
      relationWidth Q a (M : ℕ) g := by exact_mod_cast (relationWidth_spec Q a (M : ℕ) g).2
  have hc : (C : ℤ) ≤ a := by exact_mod_cast hCa
  intro j
  have hb := hbase j
  have hg0 : (0 : ℤ) ≤ g := Int.natCast_nonneg _
  omega

/-- An entire abstract trace is implemented in one literal positive
movie. The peak inventory bound controls a single fixed workspace
throughout, and the duration is linear in the actual trace length. -/
theorem exists_inventoryTrace_movie_uniform_motion_threshold {palette : Finset (Box 3)}
    (hpalette : TwoAxisCondition palette) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ palette, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∃ C : ℕ, 0 < C ∧ C₀ ≤ C ∧ ∀ (a g Q : ℕ) (ha : 0 < a)
      (base : HalfOpenLatticeBox 2) {n K : ℕ} {s t : Inventory M}
      (trace : InventoryTrace (Replacement palette M) n K s t) (source : Boundary a),
      C₀ ≤ (M : ℕ) → C ≤ a → Nat.ModEq (M : ℕ) a 1 → 6 * C ≤ g → K ≤ Q →
      source.inventory M = s → IsSparse M base (relationGap Q a (M : ℕ) g) g source →
      (∀ j, (relationWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      ∃ target : Boundary a, target.inventory M = t ∧
        IsSparse M base (relationGap Q a (M : ℕ) g) g target ∧ target.anchors.card ≤ Q ∧
        TraceMovie palette M base source target t n := by
  obtain ⟨C₀, hC₀, hstep⟩ := exists_sparseStep_uniform_motion_threshold hpalette
  obtain ⟨Ci, _, hid⟩ := exists_sparseIdentityStage_uniform_threshold hpalette
  obtain ⟨Cj, hjoin⟩ := ParticleRestGaps.exists_positive_spanning_join_uniform_threshold hpalette
  refine ⟨C₀, hC₀, ?_⟩
  intro M hM
  obtain ⟨Cs, hCs, hC₀Cs, hsingle⟩ := hstep M hM
  let C := Cs + Ci + Cj + 1
  have hs : Cs ≤ C := by dsimp [C]; omega
  have hi : Ci ≤ C := by dsimp [C]; omega
  have hj : Cj ≤ C := by dsimp [C]; omega
  refine ⟨C, by dsimp [C]; omega, hC₀Cs.trans hs, ?_⟩
  intro a g Q ha base n K s t trace
  induction trace with
  | nil s =>
    intro source hCM hCa hphase hg hK hInv hSparse hBase
    have hcount : source.anchors.card ≤ Q := by
      rw [← inventory_card M source, hInv]
      exact hK
    have hgeom := DenseContextMovies.stationary_of_margins source base (hi.trans hCa)
      (by omega) ((Nat.mul_le_mul_left 6 hi).trans hg |>.trans (relationGap_spec Q a (M : ℕ) g).1)
      (relationWidth_baseThick M Q a g Ci (hi.trans hCa) base hBase) hSparse.margin hSparse.separated
    have hfit : source.Fits base.finsetCells (4 * (M : ℕ)) := by
      intro u hu
      refine ⟨by have := hSparse.height u hu; omega,
        DenseContextMovies.square_subset_of_margin (hSparse.margin u hu)⟩
    refine ⟨source, hInv, hSparse, hcount, ?_⟩
    intro start
    exact ⟨4 * (M : ℕ), source, hid (M : ℕ) hM a base source start _ hgeom hfit (dvd_mul_left _ _),
      ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩, hInv, dvd_mul_left _ _, by have := M.pos; omega, by simp⟩
  | @append s t u n K trace hnext ih =>
    intro source hCM hCa hphase hg hK hInv hSparse hBase
    have hKQ : K ≤ Q := (Nat.le_max_left _ _).trans hK
    obtain ⟨middle, hmInv, hmSparse, hmCount, hmMovie⟩ :=
      ih source hCM hCa hphase hg hKQ hInv hSparse hBase
    have hnext' : ContextReplacement (Replacement palette M) (middle.inventory M) u := by
      simpa only [hmInv] using hnext
    obtain ⟨target, htInv, htSparse, _, htMovie⟩ := hsingle a g Q ha base middle u
      hCM (hs.trans hCa) hphase ((Nat.mul_le_mul_left 6 hs).trans hg) hmCount hmSparse hnext' hBase
    have htCount : target.anchors.card ≤ Q := by
      rw [← inventory_card M target, htInv]
      exact (Nat.le_max_right _ _).trans hK
    refine ⟨target, htInv, htSparse, htCount, ?_⟩
    intro start
    obtain ⟨H, U, hleft, hpLeft, hUInv, hMH, hHpos, hHbound⟩ := hmMovie start
    obtain ⟨L, V, hright, hpRight, hVInv, _, hML, hLpos, hLbound⟩ := htMovie (start + (H : ℤ))
    have hdepth : ∀ p ∈ U.anchors, U.height p ≤ H := fun p hp => (hleft.outputFits p hp).1
    have hglue := hjoin (M : ℕ) hM a U middle start H 0 (hj.trans hCa) hdepth hMH (dvd_zero _) hpLeft
    rw [ParticleRestGaps.spanningJoin_eq_joinRegion _ _ _ _ _ hdepth, Nat.add_zero] at hglue
    have hpositive := hleft.append hright hglue
    rw [Finset.empty_union] at hpositive
    have hphaseOut : PhaseMatched (M : ℕ) (V.shiftHeight H) target := hpRight.shiftHeight_left hMH
    refine ⟨H + L, V.shiftHeight H, hpositive, hphaseOut,
      (phase_inventory_eq M hphaseOut).trans htInv, dvd_add hMH hML, by omega, ?_⟩
    rw [Nat.succ_mul n (88 * (M : ℕ) ^ 3 + 4 * (M : ℕ))]
    omega

/-- Equal-charge sparse inventories of bounded size admit uniformly
bounded actual movies. The finite presentation supplies the trace and
the preceding theorem supplies all of its geometry. -/
theorem exists_equal_charge_movie_uniform_motion_threshold {palette : Finset (Box 3)}
    (hpalette : TwoAxisCondition palette) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ palette, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∃ C : ℕ, 0 < C ∧ C₀ ≤ C ∧ ∀ N : ℕ, ∃ L Q : ℕ, ∀ (a g : ℕ) (ha : 0 < a)
      (base : HalfOpenLatticeBox 2) (source : Boundary a) (J : Inventory M),
      C₀ ≤ (M : ℕ) → C ≤ a → Nat.ModEq (M : ℕ) a 1 → 6 * C ≤ g →
      source.anchors.card ≤ N → J.card ≤ N →
      IsSparse M base (relationGap Q a (M : ℕ) g) g source →
      Ideal.Quotient.mk (rectangleChargeIdeal palette) (inventoryPolynomial M (source.inventory M)) =
        Ideal.Quotient.mk (rectangleChargeIdeal palette) (inventoryPolynomial M J) →
      (∀ j, (relationWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      ∃ target : Boundary a, target.inventory M = J ∧
        IsSparse M base (relationGap Q a (M : ℕ) g) g target ∧ target.anchors.card ≤ Q ∧
        ∀ start : ℤ, ∃ (H : ℕ) (U : Boundary a),
          PositiveBoundaryStage palette base.finsetCells source U ∅ start H ∧
          PhaseMatched (M : ℕ) U target ∧ U.inventory M = J ∧
          (M : ℕ) ∣ H ∧ 0 < H ∧ H ≤ 4 * (M : ℕ) + L * (88 * (M : ℕ) ^ 3 + 4 * (M : ℕ)) := by
  obtain ⟨C₀, hC₀, hmovies⟩ := exists_inventoryTrace_movie_uniform_motion_threshold hpalette
  refine ⟨C₀, hC₀, ?_⟩
  intro M hM
  obtain ⟨C, hC, hC₀C, hmovie⟩ := hmovies M hM
  refine ⟨C, hC, hC₀C, fun N => ?_⟩
  obtain ⟨L, Q, htraces⟩ := exists_uniform_equal_charge_trace_bounds (P := palette) M N
  refine ⟨L, Q, ?_⟩
  intro a g ha base source J hCM hCa hphase hg hcount hJ hSparse hcharge hBase
  have hsource : (source.inventory M).card ≤ N := by rw [inventory_card]; exact hcount
  obtain ⟨n, hn, K, hK, trace⟩ := htraces (source.inventory M) J hsource hJ hcharge
  obtain ⟨target, htInv, htSparse, htCount, htMovie⟩ :=
    hmovie a g Q ha base trace source hCM hCa hphase hg hK rfl hSparse hBase
  refine ⟨target, htInv, htSparse, htCount, ?_⟩
  intro start
  obtain ⟨H, U, hp, hm, hi, hd, hpos, hb⟩ := htMovie start
  refine ⟨H, U, hp, hm, hi, hd, hpos, hb.trans ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _

end ContinuousRectangleTilings.SparseRelationRealization


