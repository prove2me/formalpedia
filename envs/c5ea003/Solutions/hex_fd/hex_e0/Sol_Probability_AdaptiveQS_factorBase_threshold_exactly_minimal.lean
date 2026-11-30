-- Prove2me | solution 1 for Probability.AdaptiveQS.factorBase_threshold_exactly_minimal
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T05:31:56.123543+00:00
-- url     : https://prove2.me/submissions/a10c71f6-7a79-4d4d-8969-f613775329da

-- Sol generated from Probability/AdaptiveQSTieSlack.lean
import Mathlib
import Definitions.hex_bf.hex_49.Def_Probability_AdaptiveQSAllocation
import Definitions.hex_f5.hex_b6.Def_Probability_AdaptiveQSPrefixOptimality
import Definitions.hex_3e.hex_75.Def_Probability_AdaptiveQSResidueRate
import Definitions.hex_5d.hex_3e.Def_Probability_AdaptiveQSSkipFlip
import Definitions.hex_ea.hex_f9.Def_Probability_AdaptiveQSTieSlack
import Theorems.hex_68.hex_db.Thm_Probability_AdaptiveQS_concordant_self
import Theorems.hex_c2.hex_a5.Thm_Probability_AdaptiveQS_exists_separated_minimal_feasible
import Theorems.hex_50.hex_6f.Thm_Probability_AdaptiveQS_keepSet_eq_of_injOn
import Theorems.hex_b7.hex_d5.Thm_Probability_AdaptiveQS_periodRate_injOn_admissible
import Theorems.hex_fd.hex_e7.Thm_Probability_AdaptiveQS_separated_subset_keepSet
import Theorems.hex_8d.hex_3e.Thm_Probability_AdaptiveQS_skip_throughput_ge
/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license.

# Tie-multiplicity slack of threshold deferral, and its arithmetic vanishing

`AdaptiveQSPrefixOptimality.lean` collapsed the deployment policy space: the minimum-work
quota-feasible schedule can always be taken *separated*, and a separated schedule sits
inside the dial threshold set `keepSet s r θ` at `θ = ` its own minimal rate.  That left
exactly one gap, recorded as the open direction "Tie-Multiplicity Slack of Threshold
Deferral": the threshold set retains *every* target whose rate equals `θ`, so it can be
strictly larger than the minimal schedule.

This file closes that gap.

* `tieClass` — the targets sitting exactly on the threshold.
* `keepSet_sdiff_eq_tieClass_sdiff` — the excess of the threshold set over a separated
  schedule is *exactly* the tie class outside it (an equality of sets, not a bound).
* `keepSet_card_eq_add_tie_slack` — hence the cardinality identity
  `|keepSet| = |T| + |tieClass \ T|`: the extra work done by the threshold policy is the
  tie multiplicity, nothing more.
* `keepSet_eq_of_injOn` — if the rate dial is injective on the targets there are no ties,
  and the threshold policy reproduces the minimal schedule *on the nose*.
* `periodRate_injOn_admissible` — the arithmetic input: on a factor base of admissible odd
  primes the exact rate `2/p` is injective, because `p ↦ 2/p` is.
* `factorBase_threshold_exactly_minimal` — the capstone: on such a factor base, whenever a
  relation quota is attainable there is a threshold whose retained set meets the quota, has
  the *minimum possible* cardinality among all quota-feasible schedules, and has throughput
  at least that of sieving the whole factor base.
* Lab note `labnote_tie_slack_is_one`: a three-target instance with a genuine tie, where the
  threshold policy does one unit of work more than the optimum — showing the slack term is
  not vacuous and that injectivity is doing real work.
-/

open Probability.AdaptiveQS

open Finset

variable {ι : Type*} [DecidableEq ι]

/-! ## The tie class of a threshold -/





/-! ## The arithmetic case: rates `2/p` are pairwise distinct -/




/-! ## Lab note — the slack is real when rates tie

Rates `(3, 3, 1)` on the three targets `{0, 1, 2}` and quota `Q = 3`.  The minimum-work
schedule is a single target, but the threshold at `θ = 3` must retain both targets of rate
`3`: the tie multiplicity is `1`, and the threshold policy does one unit of work more than
the optimum.  This is exactly the term that `keepSet_card_eq_add_tie_slack` isolates, and
that `periodRate_injOn_admissible` rules out arithmetically. -/





open Probability.AdaptiveQS in
theorem solution{N : ℤ} {FB : Finset ℕ} {Q : ℝ}
    (hFB : AdmissibleFB N FB) (hQ : 0 < Q)
    (hfeas : ∃ K ⊆ FB, Q ≤ ∑ p ∈ K, periodRate N p) :
    ∃ θ : ℝ,
      Q ≤ ∑ p ∈ keepSet FB (periodRate N) θ, periodRate N p ∧
      (∀ K ⊆ FB, Q ≤ ∑ p ∈ K, periodRate N p →
        (keepSet FB (periodRate N) θ).card ≤ K.card) ∧
      throughput FB (periodRate N)
        ≤ throughput (keepSet FB (periodRate N) θ) (periodRate N) := by
  obtain ⟨T, hTs, hTQ, hTsep, hTmin⟩ := exists_separated_minimal_feasible hfeas
  have hT : T.Nonempty := by
    rcases Finset.eq_empty_or_nonempty T with rfl | h
    · simp only [Finset.sum_empty] at hTQ
      exact absurd hTQ (not_le.mpr hQ)
    · exact h
  have hkeep : keepSet FB (periodRate N) (T.inf' hT (periodRate N)) = T :=
    keepSet_eq_of_injOn hTs hT hTsep (periodRate_injOn_admissible hFB)
  refine ⟨T.inf' hT (periodRate N), ?_, ?_, ?_⟩
  · rw [hkeep]; exact hTQ
  · rw [hkeep]; exact hTmin
  · exact skip_throughput_ge (concordant_self FB (periodRate N))
      (T.inf' hT (periodRate N)) (hT.mono (separated_subset_keepSet hTs hT))
