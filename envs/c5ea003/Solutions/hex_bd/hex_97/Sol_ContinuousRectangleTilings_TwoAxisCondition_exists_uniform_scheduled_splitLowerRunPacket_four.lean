-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_scheduled_splitLowerRunPacket_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:05:40.139704+00:00
-- url     : https://prove2.me/submissions/fa8db2ac-46c8-43ac-ba2a-bc6f7b4b2405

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_b2.hex_b8.Def_RectangleTilingsScheduledRunPacketReflection
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_03.hex_06.Def_RectangleTilingsSplitLongRunExport
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_cd.hex_2f.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_scheduled_splitUpperRunPacket_four

/-! Turn stationary collar exports inward without moving their long supports. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.SeparatedBy.reflect_same {d : ℕ} {A B : HalfOpenLatticeBox d} {gap : ℤ}
    (h : A.SeparatedBy B gap) (axis : Fin d) (c : ℤ) :
    (A.reflect axis c).SeparatedBy (B.reflect axis c) gap := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  by_cases he : j = axis
  · subst j
    simp only [HalfOpenLatticeBox.reflect, Function.update_self]
    rcases hj with h₁ | h₂
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hj



open StationaryColumnCollar ProjectedArray



end ContinuousRectangleTilings

end

/-! Weaken geometric thresholds and reflect literal directional holes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings







/-- The designated normal classification remains fixed under reflection. -/
theorem DirectionalHoleAdmissible.reflect {A B : HalfOpenLatticeBox 4} {movie : Fin 4}
    {M g₀ bound G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible A B movie M g₀ bound G kind) (axis : Fin 4) (c : ℤ) :
    DirectionalHoleAdmissible (A.reflect axis c) (B.reflect axis c) movie M g₀ bound G kind := by
  refine ⟨h.nested.axisReflect axis c, fun j => by rw [HalfOpenLatticeBox.reflect_width_eq]; exact h.minimum_width j,
    ?_, ?_⟩
  · cases kind with
    | bounded =>
      intro j
      rw [HalfOpenLatticeBox.reflect_width_eq]
      exact h.side_condition j
    | movieLong =>
      intro j hj
      rw [HalfOpenLatticeBox.reflect_width_eq]
      exact h.side_condition j hj
    | baseRun j hj =>
      refine ⟨by rw [HalfOpenLatticeBox.reflect_width_eq]; exact h.side_condition.1, ?_⟩
      intro k hk
      rw [HalfOpenLatticeBox.reflect_width_eq]
      exact h.side_condition.2 k hk
  · intro j
    have hb := h.boundary_gaps j
    by_cases he : j = axis
    · subst j
      simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      exact ⟨hb.2.imp (fun hh => by omega) (fun hh => by omega),
        hb.1.imp (fun hh => by omega) (fun hh => by omega)⟩
    · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hb



end ContinuousRectangleTilings

end

/-! Fragments of one run fall into one or two groups. Members of a
group keep the same literal normal interval. Split groups use two
separated transverse windows. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



namespace RunPortSupportGroups











theorem HasBoundedFootprints.reflectMovie {n : ℕ} {port : Fin n → HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {guard bound : ℕ} {S : RunPortSupportGroups port movie normal guard}
    (h : S.HasBoundedFootprints bound) (hn : normal ≠ movie) (c : ℤ) :
    (S.reflectMovie hn c).HasBoundedFootprints bound := by
  intro p q hs j hj hm
  simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hm] using h p q hs j hj hm

end RunPortSupportGroups
end ContinuousRectangleTilings

end

/-! Construct the reflected split packet at the actual inward face. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_uniform_scheduled_splitLowerRunPacket_four_p2mProof_122fafa0b613
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie normal : Fin 4) (hn : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      threshold ≤ (M : ℕ) → ∀ floor : ℕ,
      ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
      ∀ gapFloor : ℕ, ∃ moviePadding : ℕ,
      ∀ guard : ℕ, ∃ baseMinimum : ℕ,
      ∀ (A B : HalfOpenLatticeBox 4) (bottom top basePadding margin bound clearance buffer : ℕ)
        (band : EventInterval),
        0 < buffer → baseMinimum ≤ basePadding → basePadding + (M : ℕ) + margin ≤ clearance →
        DirectionalHoleAdmissible A B movie (M : ℕ) minimum bound clearance (.baseRun normal hn) →
        (∀ j ≠ normal, j ≠ movie → (bound : ℤ) < A.upper j - A.lower j) →
        2 * (max minimum buffer : ℤ) + (M : ℤ) ≤ B.upper normal - B.lower normal →
        let start := directionalRunWindowLower A B movie band
        let finish := directionalRunWindowUpper A B movie band
        A.lower movie ≤ start → finish ≤ A.upper movie →
        runBandLower A movie bottom band ≤ start → finish ≤ runBandUpper A movie top band →
        start + (moviePadding : ℤ) ≤ B.lower movie →
        (finish = B.upper movie ∨ B.upper movie + (moviePadding : ℤ) ≤ finish) →
        ∃ Q : ScheduledRunPortPacket P A B movie normal M bottom top
            (bound + 2 * basePadding + (M : ℕ)) a (2 * K) band,
          (∀ p, (Q.port p).lower normal < (Q.port p).upper normal ∧
            (M : ℤ) ∣ (Q.port p).upper normal - (Q.port p).lower normal) ∧
          (∀ p, (Q.port p).lower movie = start) ∧
          (∀ p, (buffer : ℤ) ≤ (Q.port p).lower normal - A.lower normal ∨
            (buffer : ℤ) ≤ A.upper normal - (Q.port p).upper normal) ∧
          (∀ p,
            ((Q.port p).lower normal = B.lower normal ∨ (buffer : ℤ) ≤ (Q.port p).lower normal - B.lower normal) ∧
            ((Q.port p).upper normal = B.upper normal ∨ (buffer : ℤ) ≤ B.upper normal - (Q.port p).upper normal)) ∧
          (∀ p j, j ≠ normal → (Q.port p).upper j - (Q.port p).lower j ≤
            2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
          (∀ p, (minimum : ℤ) ≤ (Q.port p).upper normal - (Q.port p).lower normal) ∧
          (∀ p j, j ≠ normal → j ≠ movie →
            (gapFloor : ℤ) ≤ (Q.port p).lower j - A.lower j ∧
            (gapFloor : ℤ) ≤ A.upper j - (Q.port p).upper j) ∧
          (Pairwise fun p q => (Q.port p).SeparatedBy (Q.port q) (gapFloor : ℤ)) ∧
          (∃ G : RunPortSupportGroups Q.port movie normal guard, G.HasBoundedFootprints moviePadding) ∧
          ∃ (tangent : Fin 4), tangent ≠ normal ∧ tangent ≠ movie ∧
          ∃ (left right : ℕ) (e : Fin Q.count ≃ Fin left ⊕ Fin right),
            ∀ j k, (Q.port (e.symm (Sum.inl j))).upper tangent + (guard : ℤ) ≤
              (Q.port (e.symm (Sum.inr k))).lower tangent := by
  obtain ⟨threshold, hThreshold, make⟩ := hP.exists_uniform_scheduled_splitUpperRunPacket_four movie normal hn
  refine ⟨threshold, hThreshold, fun M hM hBig floor => ?_⟩
  obtain ⟨minimum, a, K, hMin, hFloor, hA, make⟩ := make M hM hBig floor
  refine ⟨minimum, a, K, hMin, hFloor, hA, fun gapFloor => ?_⟩
  obtain ⟨moviePadding, make⟩ := make gapFloor
  refine ⟨moviePadding, fun guard => ?_⟩
  obtain ⟨baseMinimum, make⟩ := make guard
  refine ⟨baseMinimum, ?_⟩
  intro A B bottom top basePadding margin bound clearance buffer band hb hBase hClear hGeom hWide hLong
    start finish hStart hFinish hBandLo hBandHi hLow hHigh
  let c : ℤ := 0
  let A' := A.reflect movie c
  let B' := B.reflect movie c
  let W' := band.reflectTime c
  let start' := directionalRunWindowLower A' B' movie W'
  let finish' := directionalRunWindowUpper A' B' movie W'
  have hStart' : start' = c - finish := directionalRunWindowLower_reflect A B movie band c
  have hFinish' : finish' = c - start := directionalRunWindowUpper_reflect A B movie band c
  have hAL' : A'.lower movie = c - A.upper movie := Function.update_self _ _ _
  have hAU' : A'.upper movie = c - A.lower movie := Function.update_self _ _ _
  have hBL' : B'.lower movie = c - B.upper movie := Function.update_self _ _ _
  have hBU' : B'.upper movie = c - B.lower movie := Function.update_self _ _ _
  have hSettle : A'.lower movie ≤ start' := by rw [hAL', hStart']; omega
  have hLeave : finish' ≤ A'.upper movie := by rw [hAU', hFinish']; omega
  have hBandL' : runBandLower A' movie top W' ≤ start' := by
    rw [show runBandLower A' movie top W' = _ from runBandLower_reflect A movie band top c, hStart']
    omega
  have hBandU' : finish' ≤ runBandUpper A' movie bottom W' := by
    rw [show runBandUpper A' movie bottom W' = _ from runBandUpper_reflect A movie band bottom c, hFinish']
    omega
  have hMotionLo : start' = B'.lower movie ∨ start' + (moviePadding : ℤ) ≤ B'.lower movie := by
    rw [hStart', hBL']
    exact hHigh.imp (fun h => by omega) (fun h => by omega)
  have hMotionHi : B'.upper movie + (moviePadding : ℤ) ≤ finish' := by
    rw [hBU', hFinish']
    omega
  have hWide' (j : Fin 4) (hj : j ≠ normal) (hm : j ≠ movie) :
      (bound : ℤ) < A'.upper j - A'.lower j := by
    change _ < (A.reflect movie c).upper j - (A.reflect movie c).lower j
    rw [A.reflect_width_eq]
    exact hWide j hj hm
  have hNorm' : 2 * (max minimum buffer : ℤ) + (M : ℤ) ≤ B'.upper normal - B'.lower normal := by
    change _ ≤ (B.reflect movie c).upper normal - (B.reflect movie c).lower normal
    rwa [B.reflect_width_eq]
  obtain ⟨Q, hPeriod, hFace, hSupport, hEnds, hPortBound, hMinWidth, hMargin, hProtected, ⟨groups, hFrame⟩,
      tangent, hTNormal, hTMovie, left, right, e, hWindows⟩ :=
    make A' B' top bottom basePadding margin bound clearance buffer W' hb hBase hClear
      (hGeom.reflect movie c) hWide' hNorm' hSettle hLeave hBandL' hBandU' hMotionLo hMotionHi
  let R := Q.fromReflect c hn
  have hStay (G : HalfOpenLatticeBox 4) (j : Fin 4) (hj : j ≠ movie) :
      (G.reflect movie c).lower j = G.lower j ∧ (G.reflect movie c).upper j = G.upper j := by
    simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne hj, and_self]
  refine ⟨R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨groups.reflectMovie hn c, hFrame.reflectMovie hn c⟩,
    tangent, hTNormal, hTMovie, left, right, e, ?_⟩
  · intro p
    change ((Q.port p).reflect movie c).lower normal < ((Q.port p).reflect movie c).upper normal ∧
      (M : ℤ) ∣ ((Q.port p).reflect movie c).upper normal - ((Q.port p).reflect movie c).lower normal
    rw [(hStay (Q.port p) normal hn).1, (hStay (Q.port p) normal hn).2]
    exact hPeriod p
  · intro p
    change ((Q.port p).reflect movie c).lower movie = start
    rw [show ((Q.port p).reflect movie c).lower movie = c - (Q.port p).upper movie from Function.update_self _ _ _]
    have he : (Q.port p).upper movie = c - start := (hFace p).trans hFinish'
    rw [he]
    omega
  · intro p
    change (buffer : ℤ) ≤ ((Q.port p).reflect movie c).lower normal - A.lower normal ∨
      (buffer : ℤ) ≤ A.upper normal - ((Q.port p).reflect movie c).upper normal
    rw [(hStay (Q.port p) normal hn).1, (hStay (Q.port p) normal hn).2]
    have ha : A'.lower normal = A.lower normal := (hStay A normal hn).1
    have hb : A'.upper normal = A.upper normal := (hStay A normal hn).2
    have h := hSupport p
    change (buffer : ℤ) ≤ (Q.port p).lower normal - A'.lower normal ∨
      (buffer : ℤ) ≤ A'.upper normal - (Q.port p).upper normal at h
    rwa [ha, hb] at h
  · intro p
    have h := hEnds p
    simp only [B', HalfOpenLatticeBox.reflect, Function.update_of_ne hn] at h
    change (((Q.port p).reflect movie c).lower normal = B.lower normal ∨
      (buffer : ℤ) ≤ ((Q.port p).reflect movie c).lower normal - B.lower normal) ∧
      (((Q.port p).reflect movie c).upper normal = B.upper normal ∨
        (buffer : ℤ) ≤ B.upper normal - ((Q.port p).reflect movie c).upper normal)
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hn] using h
  · intro p j hj
    change ((Q.port p).reflect movie c).upper j - ((Q.port p).reflect movie c).lower j ≤
      2 * ((a * (M : ℕ) : ℕ) : ℤ)
    rw [(Q.port p).reflect_width_eq]
    exact hPortBound p j hj
  · intro p
    change (minimum : ℤ) ≤ ((Q.port p).reflect movie c).upper normal - ((Q.port p).reflect movie c).lower normal
    rw [(Q.port p).reflect_width_eq]
    exact hMinWidth p
  · intro p j hj hm
    change (gapFloor : ℤ) ≤ ((Q.port p).reflect movie c).lower j - A.lower j ∧
      (gapFloor : ℤ) ≤ A.upper j - ((Q.port p).reflect movie c).upper j
    rw [(hStay (Q.port p) j hm).1, (hStay (Q.port p) j hm).2]
    simpa only [A', HalfOpenLatticeBox.reflect, Function.update_of_ne hm] using hMargin p j hj hm
  · intro p q hpq
    exact (hProtected hpq).reflect_same movie c
  · intro j k
    change ((Q.port (e.symm (Sum.inl j))).reflect movie c).upper tangent + (guard : ℤ) ≤
      ((Q.port (e.symm (Sum.inr k))).reflect movie c).lower tangent
    rw [(hStay _ tangent hTMovie).2, (hStay _ tangent hTMovie).1]
    exact hWindows j k

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_scheduled_splitLowerRunPacket_four_p2mProof_122fafa0b613 := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_scheduled_splitLowerRunPacket_four_p2mProof_122fafa0b613
