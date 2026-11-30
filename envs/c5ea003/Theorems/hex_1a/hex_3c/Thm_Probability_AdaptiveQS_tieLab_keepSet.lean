-- Prove2me | Theorems.hex_1a.hex_3c.Thm_Probability_AdaptiveQS_tieLab_keepSet
-- name    : Probability.AdaptiveQS.tieLab_keepSet
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-10T23:54:54.706442+00:00
-- url     : https://prove2.me/theorems/1a3c8377-b53b-424c-b687-a849044b54b5
-- title:
--   The threshold at `θ = 3` retains both tied targets.
-- statement:
--   The threshold at `θ = 3` retains both tied targets.
--
--   ```lean
--   theorem Probability.AdaptiveQS.tieLab_keepSet: keepSet ({0, 1, 2} : Finset ℕ) tieLabRate 3 = {0, 1} := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Probability/AdaptiveQSTieSlack.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Probability/AdaptiveQSTieSlack.lean#L167

-- Thm stub generated from Probability/AdaptiveQSTieSlack.lean
import Mathlib
import Definitions.hex_bf.hex_49.Def_Probability_AdaptiveQSAllocation
import Definitions.hex_f5.hex_b6.Def_Probability_AdaptiveQSPrefixOptimality
import Definitions.hex_3e.hex_75.Def_Probability_AdaptiveQSResidueRate
import Definitions.hex_5d.hex_3e.Def_Probability_AdaptiveQSSkipFlip
import Definitions.hex_ea.hex_f9.Def_Probability_AdaptiveQSTieSlack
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

theorem Probability.AdaptiveQS.tieLab_keepSet: keepSet ({0, 1, 2} : Finset ℕ) tieLabRate 3 = {0, 1} := by sorry
