-- Prove2me | Theorems.hex_de.hex_1a.Thm_LocationPrivacy_eq2_attainment
-- name    : LocationPrivacy.eq2_attainment
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:15.924391+00:00
-- url     : https://prove2.me/theorems/de1a849c-441f-5cc7-9224-969139a4645b
-- title:
--   Attainment of Equation (2) — the posterior-argmax policy $\pi^*$ attains $V_X$
-- statement:
--   Let $(\mathcal A,r)$ be a decision problem with $\mathcal A$ finite and nonempty, $(X,\omega)\sim p$, each $r(a,\cdot)$ measurable and $p$-integrable, and posterior $q_x=p(\cdot\mid x)$. Let $\pi^*(x)$ be the maximizer of $a\mapsto E_{\omega\sim q_x}[r(a,\omega)]$ chosen by a fixed tie-breaking rule (the least maximizer for a linear order on $\mathcal A$). Then $\pi^*$ is measurable, $V(\pi)\le V(\pi^*)$ for every measurable policy $\pi$, and $V(\pi^*)=V_X$. Moreover every measurable policy $\pi$ with $\pi(x)\in\arg\max_a E_{\omega\sim q_x}[r(a,\omega)]$ for $p_X$-a.e. $x$ has $V(\pi)=V_X$.
--
--   Differences from the source:
--   - generalization: $\pi^*$ of Eq. (1) with ties resolved by an arbitrary but fixed rule (footnote 2) → the least-maximizer rule for any linear order on $\mathcal A$ (shown measurable), and in addition every measurable policy that maximizes the posterior expected reward for $p_X$-a.e. $x$; reason: every fixed tie rule that yields a policy (a measurable map, PDF 12) is covered by the second clause, so the statement specializes to the printed claim
--   - reading: expectations in Eq. (2) written without integrability conditions → `IsDecisionProblem`: $p$ a probability measure, each $r(a,\cdot)$ measurable and $p$-integrable; reason: the expectations $V(\pi)$ and $E_{\omega\sim q_x}[r(a,\omega)]$ must exist; excludes only rewards whose value is undefined
--   - encoding: posterior $q_x(\omega):=p(\omega\mid x)$ → a Markov kernel $q$ with $p=p_X\otimes q$ (`IsPosterior`); reason: the defining property of the conditional law; it fixes $q_x$ for $p_X$-a.e. $x$
-- source:
--   Mosaffa and Rafieian, The Privacy–Utility Trade-Off of Location Tracking in Ad Personalization, arXiv:2603.12374v1, attainment claim after Eq. (2), §4, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_8d.hex_2a.Def_LocationPrivacy_DecisionProblem

open MeasureTheory ProbabilityTheory

namespace LocationPrivacy

/-- **Attainment of Equation (2)** (Mosaffa and Rafieian, arXiv:2603.12374v1, §4, p. 12, PDF 12): "The optimal
policy `π*(x)` defined in Equation 1 attains this supremum by maximizing expected reward for each
observation."

Let `(A, r)` be a decision problem with finite nonempty `A`, `(X, ω) ∼ p` and posterior `q`. Let
`π*(x)` be the maximizer of `a ↦ E_{ω∼q_x}[r(a, ω)]` chosen by a fixed tie-breaking rule (the least
maximizer for a linear order on `A`). Then `π*` is a (measurable) policy, `V(π) ≤ V(π*)` for every
measurable policy `π`, and `V(π*) = V_X`. More generally, every measurable policy `π` with
`π(x) ∈ argmax_a E_{ω∼q_x}[r(a, ω)]` for `p_X`-almost every `x` (any other fixed tie-breaking rule
that yields a policy) has `V(π) = V_X`.

**Formalization Note.** `IsDecisionProblem p r` says `p` is a probability measure and each
`r(a, ·)` is measurable and `p`-integrable, so every `V(π)` is a genuine expectation and the
supremum `V_X` is over a nonempty family that is bounded above. -/
theorem eq2_attainment {𝒳 Ω A : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω] [Fintype A]
    [Nonempty A] [LinearOrder A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Measure (𝒳 × Ω)) (r : A → Ω → ℝ) (q : Kernel 𝒳 Ω)
    (hp : IsDecisionProblem p r) (hq : IsPosterior p q) :
    Measurable (optPolicy q r) ∧
      (∀ π : 𝒳 → A, Measurable π → value p r π ≤ value p r (optPolicy q r)) ∧
      value p r (optPolicy q r) = valueOfInfo p r ∧
      ∀ π : 𝒳 → A, Measurable π →
        (∀ᵐ x ∂p.fst, ∀ a, postReward q r a x ≤ postReward q r (π x) x) →
          value p r π = valueOfInfo p r := by sorry

end LocationPrivacy
