-- Prove2me | Theorems.hex_e8.hex_47.Thm_ReputationExit_proposition_5_v2
-- name    : ReputationExit.proposition_5_v2
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:00:43.954307+00:00
-- url     : https://prove2.me/theorems/e84737a2-5f9d-50af-ac79-08b89d389ba7
-- title:
--   Proposition 5 — essentially unique cutoff play and monotone success threshold (corrected: costs in a compact interval of $(0,\infty)$)
-- statement:
--   Fix $0<\underline c\le\bar c$. There is $\tilde\varsigma>0$ (depending on $\underline c,\bar c$) such that for every $\varsigma\in(0,\tilde\varsigma)$ at which Assumption 3 holds there are functions $x^*,\theta^*$ with: (1) for every $c\in[\underline c,\bar c]$ the cutoff strategy $1\{x<x^*(c)\}$ survives iterated deletion of strictly dominated strategies, and every surviving strategy equals it almost everywhere under the law of a signal; (2) $\theta^*$ is strictly decreasing on $[\underline c,\bar c]$, and for every $c\in[\underline c,\bar c]$ and $\theta$, $\int 1\{x<x^*(c)\}\,dF_{x\mid\theta}\ge\theta$ iff $\theta\le\theta^*(c)$.
--
--   Differences from the source:
--   - reading: "(essentially) unique" → equality almost everywhere under the signal law; reason: the cutoff signal itself is a null tie
--   - encoding: a unit continuum of dissidents and their strategies → measurable attack profiles pi: R -> [0,1] (fraction attacking at each signal); an individual strategy, pure or behavioural, is such a profile; reason: each dissident's payoff depends on the others only through the aggregate attack; iterated deletion is taken over countably many rounds
--   - reading: Assumption 3 (2)-(3) "decreasing in its second argument" → the conditional CDFs are antitone in the conditioning signal; reason: weak monotonicity, the less restrictive reading
--   - correction: "for all $c$" with one noise threshold → all $c$ in a compact interval $[\underline c,\bar c]\subset(0,\infty)$, with $\tilde\varsigma$ depending on the interval; reason: for a fixed $\varsigma$, a Gaussian prior and logistic noise satisfy Assumption 3, yet the posterior probability of $\theta>1$ (resp. $\theta<0$) is bounded away from $0$ uniformly in the signal, so for $c$ large attacking is strictly dominated at every signal and for $c$ small it is strictly dominant at every signal, and no finite cutoff survives. The source's own action set is $C=[0,\bar c]$ restricted to $\{c:\kappa(c)<1\}$ (p. 19, footnote 19), so the upper bound is in the source; the lower bound is an added restriction
--
--   **Formalization Note.** This statement supersedes `ReputationExit.proposition_5`, which quantified over all $c>0$ with a single noise threshold and was disproved. It has not been proved; in particular the uniqueness part rests on the source's appeal to standard global-games arguments.
-- source:
--   arXiv:2404.18884v8, Proposition 5, pp. 20-21

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

/-- Luo, arXiv:2404.18884v8, Proposition 5, pp. 20--21: for small noise, cutoff play is the
essentially unique strategy surviving iterated deletion of strictly dominated strategies, and the
success threshold `θ*` is strictly decreasing.

Corrected version: the cost ranges over a compact interval `[clo, chi] ⊂ (0, ∞)` and the noise
threshold `ς̃` may depend on that interval. With `ς` fixed and `c → ∞` (or `c → 0`) attacking is
strictly dominated (resp. strictly dominant) at every signal for noise with exponential tails, so
no finite cutoff survives. -/
theorem proposition_5_v2 (G : RegimeGame) (clo chi : ℝ) (hclo : 0 < clo)
    (hchi : clo ≤ chi) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c := by sorry

end ReputationExit
