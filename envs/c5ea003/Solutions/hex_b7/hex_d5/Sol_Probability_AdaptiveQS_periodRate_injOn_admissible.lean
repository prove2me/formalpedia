-- Prove2me | solution 1 for Probability.AdaptiveQS.periodRate_injOn_admissible
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T05:29:45.24332+00:00
-- url     : https://prove2.me/submissions/ad832d7b-2360-48fe-92f6-8c74f7ed625a

-- Sol generated from Probability/AdaptiveQSTieSlack.lean
import Mathlib
import Definitions.hex_bf.hex_49.Def_Probability_AdaptiveQSAllocation
import Definitions.hex_f5.hex_b6.Def_Probability_AdaptiveQSPrefixOptimality
import Definitions.hex_3e.hex_75.Def_Probability_AdaptiveQSResidueRate
import Definitions.hex_5d.hex_3e.Def_Probability_AdaptiveQSSkipFlip
import Definitions.hex_ea.hex_f9.Def_Probability_AdaptiveQSTieSlack
import Theorems.hex_f3.hex_dd.Thm_Probability_AdaptiveQS_periodRate_eq_two_div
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
theorem solution{N : ℤ} {FB : Finset ℕ} (hFB : AdmissibleFB N FB) :
    Set.InjOn (periodRate N) FB := by
  intro p hp q hq hpq
  obtain ⟨hpprime, hp2, hpN, hpsq⟩ := hFB p hp
  obtain ⟨hqprime, hq2, hqN, hqsq⟩ := hFB q hq
  haveI : Fact p.Prime := ⟨hpprime⟩
  haveI : Fact q.Prime := ⟨hqprime⟩
  rw [periodRate_eq_two_div hp2 hpN hpsq, periodRate_eq_two_div hq2 hqN hqsq] at hpq
  have hppos : (0:ℝ) < p := by exact_mod_cast hpprime.pos
  have hqpos : (0:ℝ) < q := by exact_mod_cast hqprime.pos
  have : (p : ℝ) = q := by
    field_simp at hpq
    linarith
  exact_mod_cast this
