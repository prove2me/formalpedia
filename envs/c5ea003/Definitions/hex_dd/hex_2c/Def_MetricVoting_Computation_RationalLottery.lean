-- Prove2me | Definitions.hex_dd.hex_2c.Def_MetricVoting_Computation_RationalLottery
-- name    : MetricVoting_Computation_RationalLottery
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:27.100202+00:00
-- url     : https://prove2.me/theorems/dd2c197a-f09f-57a8-a40d-35fa60302356
-- title:
--   Rational approximation of finite lotteries
-- statement:
--   This file proves density of rational finite lotteries in total variation (in
--   fact, in the stronger `ℓ¹` distance).  The construction rounds every mass but
--   one down to a nearby rational and assigns the remaining rational mass to a
--   distinguished state.  Consequently, states having exact mass zero can retain
--   mass zero in the rational approximation.

import Definitions.hex_06.hex_d9.Def_MetricVoting_Computation_ExpLog
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Rational approximation of finite lotteries

This file proves density of rational finite lotteries in total variation (in
fact, in the stronger `ℓ¹` distance).  The construction rounds every mass but
one down to a nearby rational and assigns the remaining rational mass to a
distinguished state.  Consequently, states having exact mass zero can retain
mass zero in the rational approximation.
-/

set_option autoImplicit false

namespace MetricVoting.Computation

open scoped BigOperators
open Finset

noncomputable section

/-- A finite lottery whose probabilities are rational. -/
structure RationalLottery (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℚ
  nonneg : ∀ ω, 0 ≤ mass ω
  sum_mass : ∑ ω : Ω, mass ω = 1

namespace RationalLottery

variable {Ω : Type*} [Fintype Ω]

/-- `ℓ¹` distance from a real probability vector. -/
def l1Distance (q : RationalLottery Ω) (p : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, |(q.mass ω : ℝ) - p ω|

theorem cast_sum_mass (q : RationalLottery Ω) :
    ∑ ω : Ω, (q.mass ω : ℝ) = 1 := by
  exact_mod_cast q.sum_mass

private lemma exists_rat_below_near (x δ : ℝ) (hx : 0 ≤ x) (hδ : 0 < δ) :
    ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ x ∧ x - (q : ℝ) < δ ∧
      (x = 0 → q = 0) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · exact ⟨0, by norm_num, by norm_num, by simpa using hδ, fun _ ↦ rfl⟩
  · have hmax : max 0 (x - δ) < x := by
      rw [max_lt_iff]
      exact ⟨hxpos, sub_lt_self x hδ⟩
    obtain ⟨q, hlow, hupp⟩ := exists_rat_btwn hmax
    refine ⟨q, ?_, hupp.le, ?_, fun hzero ↦ (hxpos.ne' hzero).elim⟩
    · exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hlow).le
    · linarith [lt_of_le_of_lt (le_max_right _ _) hlow]

/-- Every finite real lottery has a rational approximation in `ℓ¹`, and exact
zero masses may be kept at zero. -/
theorem exists_l1_approximation [Nonempty Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω : Ω, p ω = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : RationalLottery Ω,
      q.l1Distance p < ε ∧ ∀ ω, p ω = 0 → q.mass ω = 0 := by
  classical
  have hsumpos : 0 < ∑ ω : Ω, p ω := by rw [hsum]; norm_num
  have hex : ∃ ω ∈ (Finset.univ : Finset Ω), 0 < p ω :=
    (Finset.sum_pos_iff_of_nonneg (fun ω _ ↦ hp ω)).mp hsumpos
  let ω₀ : Ω := Classical.choose hex
  have hω₀pos : 0 < p ω₀ := (Classical.choose_spec hex).2
  let δ : ℝ := ε / (4 * Fintype.card Ω)
  have hcard : 0 < Fintype.card Ω := Fintype.card_pos
  have hδ : 0 < δ := by positivity
  have hchoice : ∀ ω : Ω, ∃ a : ℚ,
      0 ≤ a ∧ (a : ℝ) ≤ p ω ∧ p ω - (a : ℝ) < δ ∧
        (p ω = 0 → a = 0) := by
    intro ω
    exact exists_rat_below_near (p ω) δ (hp ω) hδ
  choose a ha0 hale hclose hzero using hchoice
  let s : Finset Ω := Finset.univ.erase ω₀
  let a₀ : ℚ := 1 - ∑ ω ∈ s, a ω
  let mass : Ω → ℚ := fun ω => if ω = ω₀ then a₀ else a ω
  have hsum_other_real :
      ∑ ω ∈ s, (a ω : ℝ) ≤ ∑ ω ∈ s, p ω := by
    exact Finset.sum_le_sum fun ω _ ↦ hale ω
  have hp_sum_split : p ω₀ + ∑ ω ∈ s, p ω = 1 := by
    calc
      p ω₀ + ∑ ω ∈ s, p ω = ∑ ω : Ω, p ω := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ω₀)]
        simp [s, add_comm]
      _ = 1 := hsum
  have ha₀_nonneg : 0 ≤ a₀ := by
    have hother : ∑ ω ∈ s, (a ω : ℝ) ≤ 1 := by
      calc
        ∑ ω ∈ s, (a ω : ℝ) ≤ ∑ ω ∈ s, p ω := hsum_other_real
        _ ≤ 1 := by linarith [hp ω₀]
    have : (0 : ℝ) ≤ (a₀ : ℚ) := by
      dsimp [a₀]
      push_cast
      linarith
    exact_mod_cast this
  have hmass_nonneg : ∀ ω, 0 ≤ mass ω := by
    intro ω
    by_cases hω : ω = ω₀
    · simp [mass, hω, ha₀_nonneg]
    · simp [mass, hω, ha0]
  have hmass_sum : ∑ ω : Ω, mass ω = 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ω₀)]
    simp only [mass, if_pos]
    have herase : ∀ ω ∈ s, mass ω = a ω := by
      intro ω hω
      have hne : ω ≠ ω₀ := by simpa [s] using hω
      simp [mass, hne]
    rw [Finset.sum_congr rfl herase]
    simp [a₀, s]
  let q : RationalLottery Ω :=
    ⟨mass, hmass_nonneg, hmass_sum⟩
  have hdiff_other_nonneg (ω : Ω) :
      0 ≤ p ω - (a ω : ℝ) := sub_nonneg.mpr (hale ω)
  have hspecial :
      (q.mass ω₀ : ℝ) - p ω₀ =
        ∑ ω ∈ s, (p ω - (a ω : ℝ)) := by
    dsimp [q]
    simp only [mass, if_pos]
    dsimp [a₀]
    push_cast
    rw [Finset.sum_sub_distrib]
    linarith [hp_sum_split]
  have hspecial_nonneg : 0 ≤ (q.mass ω₀ : ℝ) - p ω₀ := by
    rw [hspecial]
    exact Finset.sum_nonneg fun ω _ ↦ hdiff_other_nonneg ω
  have hl1_identity :
      q.l1Distance p =
        2 * ∑ ω ∈ s, (p ω - (a ω : ℝ)) := by
    unfold l1Distance
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ω₀)]
    rw [abs_of_nonneg hspecial_nonneg, hspecial]
    have hother : ∀ ω ∈ s,
        |(q.mass ω : ℝ) - p ω| = p ω - (a ω : ℝ) := by
      intro ω hω
      have hne : ω ≠ ω₀ := by simpa [s] using hω
      have hq : q.mass ω = a ω := by simp [q, mass, hne]
      rw [hq]
      rw [abs_of_nonpos]
      · ring
      · exact sub_nonpos.mpr (hale ω)
    rw [Finset.sum_congr rfl hother]
    ring
  have hsum_close :
      ∑ ω ∈ s, (p ω - (a ω : ℝ)) ≤ Fintype.card Ω * δ := by
    calc
      ∑ ω ∈ s, (p ω - (a ω : ℝ)) ≤ ∑ _ω ∈ s, δ := by
        exact Finset.sum_le_sum fun ω _ ↦ (hclose ω).le
      _ = s.card * δ := by simp
      _ ≤ Fintype.card Ω * δ := by
        gcongr
        exact Finset.card_le_univ s
  have hl1 : q.l1Distance p < ε := by
    rw [hl1_identity]
    calc
      2 * ∑ ω ∈ s, (p ω - (a ω : ℝ))
          ≤ 2 * (Fintype.card Ω * δ) := by gcongr
      _ = ε / 2 := by
        dsimp [δ]
        field_simp
        ring
      _ < ε := by linarith
  refine ⟨q, hl1, ?_⟩
  intro ω hω
  by_cases heq : ω = ω₀
  · subst heq
    exact (hω₀pos.ne' hω).elim
  · simp [q, mass, heq, hzero ω hω]

end RationalLottery

end

end MetricVoting.Computation


