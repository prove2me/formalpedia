-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_clipped_movieEventSchedule_with_clearance
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:44:17.870344+00:00
-- url     : https://prove2.me/submissions/4de7b57d-db86-44fc-8fb8-bebb2325179b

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
import Definitions.hex_76.hex_99.Def_RectangleTilingsMovieEventRecodingSchedule
import Definitions.hex_87.hex_63.Def_RectangleTilingsSidePortSchedule
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-! Reserve actual periodic recoding gaps while keeping the early
physical endpoint padding independent of the late recoding length. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000

noncomputable section

namespace ContinuousRectangleTilings



private theorem EventInterval.rebase_width (A : EventInterval) (c : ℤ) :
    (A.rebase c).width = A.width := by
  simp [EventInterval.width, EventInterval.rebase]

/-- The broad cluster envelopes contain the late recoding collars.
Only their inset cores are assigned to actual physical events. -/
theorem exists_clipped_movieEventSchedule_with_clearance_p2mProof_348f58022fc0 {ι : Type*} [DecidableEq ι]
    (events : Finset ι) (source : ι → EventInterval) (M initial padding collar : ℕ)
    (hM : 0 < M) (hCollar : M ∣ collar) (work : ℕ → ℕ) (hWork : Monotone work)
    (start finish : ℤ) (hFinish : finish ≡ start [ZMOD (M : ℤ)])
    (hWidth : ∀ p ∈ events, (source p).width ≤ initial)
    (hInterior : ∀ p ∈ events, start + (padding : ℤ) ≤ (source p).lower ∧
      (source p).upper + (padding : ℤ) ≤ finish) :
    ∃ (clusters : Finset (Finset ι)) (ordered : List (Finset ι)) (band : Finset ι → EventInterval),
      IsEventPartition events clusters ∧ clusters.card ≤ events.card ∧
      ordered.Nodup ∧ ordered.toFinset = clusters ∧
      ordered.Pairwise (fun A B => (band A).upper + 2 * (collar : ℤ) < (band B).lower) ∧
      ∀ C ∈ clusters,
        start ≤ (band C).lower ∧ (band C).upper ≤ finish ∧
        (band C).lower ≡ start [ZMOD (M : ℤ)] ∧ (band C).upper ≡ start [ZMOD (M : ℤ)] ∧
        (band C).width ≤ eventClusterWorkBound initial (padding + collar) M work events.card ∧
        (∀ p ∈ C, (band C).lower + (padding : ℤ) ≤ (source p).lower ∧
          (source p).upper + (padding : ℤ) ≤ (band C).upper) := by
  let src (p : ι) := (source p).rebase (-start)
  let envelope (C : Finset ι) := eventWorkEnvelope M (padding + collar) work hM (eventPhysicalHull src C)
  let env (C : Finset ι) := (envelope C).rebase start
  obtain ⟨clusters, hPart, hCount, _, hEnvWidth, hSep⟩ :=
    exists_separated_eventWorkEnvelopes events src initial (padding + collar) M work hWork hM
      (fun p hp => (EventInterval.rebase_width (source p) (-start)).symm ▸ hWidth p hp)
  let lower (C : Finset ι) := max start ((env C).lower + (collar : ℤ))
  let upper (C : Finset ι) := min finish ((env C).upper - (collar : ℤ))
  have hBuf (C : Finset ι) (p : ι) (hp : p ∈ C) :
      (env C).lower + (collar : ℤ) + (padding : ℤ) ≤ (source p).lower ∧
      (source p).upper + (padding : ℤ) ≤ (env C).upper - (collar : ℤ) := by
    have hh := eventWorkEnvelope_member_padding src hp M (padding + collar) work hM
    change (envelope C).lower + ((padding + collar : ℕ) : ℤ) ≤ (source p).lower - start ∧
      (source p).upper - start + ((padding + collar : ℕ) : ℤ) ≤ (envelope C).upper at hh
    change (envelope C).lower + start + (collar : ℤ) + (padding : ℤ) ≤ (source p).lower ∧
      (source p).upper + (padding : ℤ) ≤ (envelope C).upper + start - (collar : ℤ)
    push_cast at hh
    omega
  have hFit (C : Finset ι) (hC : C ∈ clusters) : lower C ≤ upper C := by
    obtain ⟨p, hp⟩ := hPart.nonempty C hC
    have hInside := hInterior p (hPart.members_subset hC hp)
    have hWide := (source p).ordered
    have hp' := hBuf C p hp
    dsimp only [lower, upper]
    omega
  let band (C : Finset ι) := if h : lower C ≤ upper C then ⟨lower C, upper C, h⟩ else EventInterval.point start
  have read (C : Finset ι) (hC : C ∈ clusters) :
      (band C).lower = lower C ∧ (band C).upper = upper C := by simp [band, hFit C hC]
  have hApart (C : Finset ι) (hC : C ∈ clusters) (D : Finset ι) (hD : D ∈ clusters) (hn : C ≠ D) :
      (band C).upper + 2 * (collar : ℤ) < (band D).lower ∨
        (band D).upper + 2 * (collar : ℤ) < (band C).lower := by
    have h := hSep C hC D hD hn
    have hC₁ := (read C hC).1
    have hC₂ := (read C hC).2
    have hD₁ := (read D hD).1
    have hD₂ := (read D hD).2
    change (envelope C).upper < (envelope D).lower ∨ (envelope D).upper < (envelope C).lower at h
    dsimp only [lower, upper, env, EventInterval.rebase] at hC₁ hC₂ hD₁ hD₂
    rcases h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hSeparated (C : Finset ι) (hC : C ∈ clusters) (D : Finset ι) (hD : D ∈ clusters) (hn : C ≠ D) :
      (band C).Separated (band D) := by
    change (band C).upper < (band D).lower ∨ (band D).upper < (band C).lower
    rcases hApart C hC D hD hn with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  obtain ⟨ordered, hNodup, hOrdered, hOrder⟩ := EventInterval.exists_chronological_list clusters band hSeparated
  refine ⟨clusters, ordered, band, hPart, hCount, hNodup, hOrdered, ?_, ?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro j k hj hk hjk
    have hC : ordered[j] ∈ clusters := by
      rw [← hOrdered, List.mem_toFinset]
      exact List.getElem_mem hj
    have hD : ordered[k] ∈ clusters := by
      rw [← hOrdered, List.mem_toFinset]
      exact List.getElem_mem hk
    have hTime := List.pairwise_iff_getElem.mp hOrder j k hj hk hjk
    have hn : ordered[j] ≠ ordered[k] := by
      intro he
      have hh := (band ordered[j]).ordered
      rw [← he] at hTime
      omega
    have hOther := (band ordered[k]).ordered
    have hThis := (band ordered[j]).ordered
    rcases hApart _ hC _ hD hn with h | h
    · exact h
    · omega
  intro C hC
  obtain ⟨hL, hU⟩ := read C hC
  have hColZ : (M : ℤ) ∣ (collar : ℤ) := by exact_mod_cast hCollar
  have hCol := Int.modEq_zero_iff_dvd.mpr hColZ
  obtain ⟨hpL, hpU⟩ := eventWorkEnvelope_dvd M (padding + collar) work hM (eventPhysicalHull src C)
  have hEnvL : (env C).lower + (collar : ℤ) ≡ start [ZMOD (M : ℤ)] := by
    change (envelope C).lower + start + (collar : ℤ) ≡ start [ZMOD (M : ℤ)]
    simpa only [zero_add, add_zero] using ((Int.modEq_zero_iff_dvd.mpr hpL).add (Int.ModEq.refl start)).add hCol
  have hEnvU : (env C).upper - (collar : ℤ) ≡ start [ZMOD (M : ℤ)] := by
    change (envelope C).upper + start - (collar : ℤ) ≡ start [ZMOD (M : ℤ)]
    simpa only [zero_add, sub_zero] using ((Int.modEq_zero_iff_dvd.mpr hpU).add (Int.ModEq.refl start)).sub hCol
  refine ⟨hL.symm ▸ le_max_left _ _, hU.symm ▸ min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    dsimp only [lower]
    rcases le_total start ((env C).lower + (collar : ℤ)) with h | h
    · simpa only [max_eq_right h] using hEnvL
    · rw [max_eq_left h]
  · rw [hU]
    dsimp only [upper]
    rcases le_total finish ((env C).upper - (collar : ℤ)) with h | h
    · simpa only [min_eq_left h] using hFinish
    · simpa only [min_eq_right h] using hEnvU
  · apply le_trans _ (hEnvWidth C hC)
    change (band C).width ≤ (envelope C).width
    apply Int.ofNat_le.mp
    rw [(band C).width_cast, (envelope C).width_cast, hL, hU]
    dsimp only [lower, upper, env, EventInterval.rebase]
    omega
  · intro p hp
    have hI := hInterior p (hPart.members_subset hC hp)
    have hB := hBuf C p hp
    rw [hL, hU]
    dsimp only [lower, upper]
    omega

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_clipped_movieEventSchedule_with_clearance_p2mProof_348f58022fc0 := @ContinuousRectangleTilings.exists_clipped_movieEventSchedule_with_clearance_p2mProof_348f58022fc0
