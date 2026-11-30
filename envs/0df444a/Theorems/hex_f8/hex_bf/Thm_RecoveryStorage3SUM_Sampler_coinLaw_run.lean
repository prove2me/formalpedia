-- Prove2me | Theorems.hex_f8.hex_bf.Thm_RecoveryStorage3SUM_Sampler_coinLaw_run
-- name    : RecoveryStorage3SUM.Sampler.coinLaw_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:20:12.202113+00:00
-- url     : https://prove2.me/theorems/f8bfba10-d6b0-4dc8-8744-5e105c423ed5
-- title:
--   The coin law of an adaptive sampler run equals its sampler probability
-- statement:
--   Let $s$ be an adaptive sampler with values in $\alpha$, let $E$ be an event on $\alpha$, and let $c\in\mathbb N$. Run $s$ on a coin sequence $\omega$ drawn from the product of uniform laws on $[0,1]^{\mathbb N}$, consuming the coins from index $c$ on. Then the event that the result satisfies $E$ is measurable, and
--
--   $$\Pr_\omega\bigl[E(\mathrm{run}(s,\omega,c))\bigr]=\Pr_s[E],$$
--
--   where the right-hand side is the recursively defined sampler probability (uniform averages over each draw).
--
--   This identifies the probability of an event of a randomized word-RAM preprocessing, whose coin instructions follow the sampler, with an explicit finite average. It is the adaptive form of the coin bridge used for Lemma 2.3: the number and ranges of the draws may depend on earlier draws, as in the attempt loop of Algorithm 1.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1, p.7; randomness model of §2, p.6

import Mathlib
import Definitions.hex_a8.hex_e2.Def_RecoveryStorage3SUM_Sampler

set_option autoImplicit false

namespace RecoveryStorage3SUM.Sampler

open MatroidSensOracle RecoveryStorage3SUM.Sampler

theorem coinLaw_run {α : Type} (s : Sampler α) (E : α → Prop) (c : ℕ) :
    MeasurableSet {ω : Coins | E (s.run ω c).1} ∧
      coinLaw {ω : Coins | E (s.run ω c).1} = ENNReal.ofReal (s.prob E) := by sorry

end RecoveryStorage3SUM.Sampler
