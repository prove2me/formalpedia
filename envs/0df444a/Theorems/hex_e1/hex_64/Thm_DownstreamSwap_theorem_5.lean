-- Prove2me | Theorems.hex_e1.hex_64.Thm_DownstreamSwap_theorem_5
-- name    : DownstreamSwap.theorem_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:37.416905+00:00
-- url     : https://prove2.me/theorems/e164fcc8-9b1c-5566-92b1-e94342579d2a
-- title:
--   Theorem 5 — a forecaster with $\mathrm{MDSR}(k)=O(dL\sqrt{kT\ln T})$ with probability $1-T^{-2d}$
-- statement:
--   There is a universal constant $c>0$ such that for every $d\ge1$, $k\ge1$, $T\ge1$ and every nonempty convex compact $C\subseteq[0,1]^d$ there is a forecaster (producing $\hat y_t\in C$ from the past transcript $\pi_{t-1}$, possibly randomized) such that for every adaptive, randomized adversary (producing $y_t\in C$ from $\pi_{t-1}$) and every $L\ge0$ bounding the $\ell_\infty$-Lipschitz constants of the affine utilities $C\to[0,1]$: with probability at least $1-1/T^{2d}$,
--   $$\mathrm{MDSR}_{\pi_T}(k)\le c\,d\,L\sqrt{kT\ln T}.$$
--   The maximum over all agents with $k$ actions is inside the probability.
--
--   Differences from the source:
--   - encoding: MDSR_{π_T}(k) = O(dL√(kT ln T)) → MDSR_{π_T}(k) ≤ c·d·L·√(k·T·ln T) with one universal c > 0 chosen before d, k, T, C, the forecaster, the adversary and L; reason: the O(·) constant of Theorem 5 is universal (its proof gives an absolute constant)
--   - encoding: prediction space C ⊆ [0,1]^d → C nonempty, convex, compact, C ⊆ [0,1]^d; d ≥ 1; reason: Section 1.1's prediction space is convex and compact; a forecaster with values in C exists only if C is nonempty
--   - encoding: forecasting algorithm based on π_{t−1}; (possibly adaptive and randomized) adversary mapping transcripts to outcomes → forecaster and adversary are history-dependent Markov kernels (Strategy) with values in C; given π_{t−1} the forecast and the outcome are drawn independently; law F A T is the law of π_T; reason: the protocol of Section 1.1 (the adversary sees π_{t−1}, not the realized ŷ_t, and may randomize); against a forecaster without hidden state an adversary with private memory induces the same transcript law as a history kernel
--   - encoding: with probability at least 1 − 1/T^{2d} → the (outer) measure of the failure event is at most 1/T^{2d}; the good event also says the transcript lies in C; reason: equal for measurable events and never weaker otherwise; the transcript lies in C almost surely, and the clause rules out the junk value of the real supremum outside C
--   - encoding: L the ℓ∞-Lipschitz constant of the utilities in the outcome → any L ≥ 0 such that every affine f : C → [0,1] is L-Lipschitz on C in the sup norm (IsLipBound), quantified after the forecaster; reason: p. 3 defines L as an upper bound on these Lipschitz constants; the forecaster does not know L
--   - encoding: MDSR(k) = max over u : [k] × C → [0,1] → real ⨆ over utilities Fin k → (Fin d → ℝ) → ℝ affine on C with values in [0,1] on C; actions Fin k with k ≥ 1 and smallest-index tie-break; reason: on transcripts in C the values are nonempty and bounded by T, so the supremum is the paper's max over the (relabelled) action set [k]
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Theorem 5, p. 13

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_dc.hex_19.Def_DownstreamSwap_Protocol

namespace DownstreamSwap

open MeasureTheory ProbabilityTheory

/-- **Theorem 5** (Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret,
arXiv:2606.29533v1, Theorem 5, p. 13). Fix a prediction space `C ⊆ [0,1]^d` and `k ∈ ℕ`. There is
an algorithm that produces forecasts `ŷ_t` from the past transcript `π_{t−1}` such that for every
(possibly adaptive and randomized) adversary, with probability at least `1 − 1/T^{2d}`,
`MDSR_{π_T}(k) = O(d L √(k T ln T))`.

**Formalization Note.**
* The `O(·)` is an explicit universal constant `c > 0`, chosen before `d`, `k`, `T`, `C`, `L`.
* The forecaster `F` may depend on `d`, `k`, `T` and `C` (the paper's algorithm takes `k` as an
  input and is instantiated with `T`); it is a history-dependent randomized strategy with values in
  `C`, chosen before the adversary. The adversary `A` is any history-dependent randomized strategy
  with values in `C` (`Def_DownstreamSwap_Protocol`); it sees `π_{t−1}` but not the realized `ŷ_t`.
* `L` is any nonnegative upper bound on the `ℓ∞`-Lipschitz constants of the affine utilities
  `C → [0,1]` (p. 3); it is quantified after the forecaster, which does not know it.
* `C` is a nonempty convex compact subset of `[0,1]^d` (Section 1.1); nonempty because a
  forecaster with values in `C` must exist; `d ≥ 1`, `k ≥ 1` (`NeZero k`), `T ≥ 1` rounds.
* The statement bounds the probability of the failure event by `1/T^{2d}`. The good event is
  "the transcript lies in `C` and `MDSR_{π_T}(k) ≤ c·d·L·√(k T ln T)`"; the supremum over all
  utilities sits inside the event (one event for all agents at once). Bounding the (outer) measure
  of the failure event is the paper's "with probability at least `1 − 1/T^{2d}`".
-/
theorem theorem_5 :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (k : ℕ) [NeZero k] (T : ℕ), 1 ≤ T →
      ∀ C : Set (Fin d → ℝ), C.Nonempty → Convex ℝ C → IsCompact C → C ⊆ cube d →
      ∃ F : Strategy d, IsStrategyIn C F ∧ ∀ A : Strategy d, IsStrategyIn C A →
        ∀ L : ℝ, 0 ≤ L → IsLipBound C L →
          law F A T {π | ¬ ((∀ t, (π t).1 ∈ C ∧ (π t).2 ∈ C) ∧
              mdsr C k π ≤ c * d * L * Real.sqrt (k * T * Real.log T))} ≤
            ENNReal.ofReal (1 / (T : ℝ) ^ (2 * d)) := by sorry

end DownstreamSwap
