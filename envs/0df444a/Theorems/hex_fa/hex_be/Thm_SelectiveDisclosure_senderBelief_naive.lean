-- Prove2me | Theorems.hex_fa.hex_be.Thm_SelectiveDisclosure_senderBelief_naive
-- name    : SelectiveDisclosure.senderBelief_naive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:47:31.551718+00:00
-- url     : https://prove2.me/theorems/fabe0b87-ac00-500a-953a-764e0e642461
-- title:
--   The sender's belief at every experimenting information set is the naive posterior
-- statement:
--   Consider the selective-disclosure game with environment $(\Theta,A,\pi_0,u^s,u^r)$ and type distribution $p\in\Delta(\mathbb N)$. Let $\nu$ be a conditional probability system on the feasible plays that is induced by a sender strategy $\sigma^s$ (conditions 2-3 of the PEBE definition). Let $(t,h)$ be an experimenting information set of the sender, where $h=[(\sigma_0,s_0),(\sigma_1,s_1),\dots,(\sigma_k,s_k)]$ is a nonempty history of experiment-outcome pairs, and suppose $(t,h)$ contains a feasible play.
--
--   Then for every state $\theta$, the sender's belief at $(t,h)$ is the naive posterior $\hat\pi_h$:
--
--   $$
--   \mu(\theta\mid t,h)\;=\;\hat\pi_h(\theta)\;=\;\frac{\pi_0(\theta)\prod_{i=0}^{k}\sigma_i(s_i\mid\theta)}{\sum_{\theta'}\pi_0(\theta')\prod_{i=0}^{k}\sigma_i(s_i\mid\theta')}.
--   $$
--
--   This holds at every information set, on or off the equilibrium path. The sender observes its whole history, and the consistency conditions on the CPS then force its belief to be the Bayes posterior of that history. The result is used for the sender's sequential rationality in every continuation game, in particular after deviations, which the existence arguments (Theorem 1, Theorem 3, footnote 10) must handle. It extends [the case of a single initial pair](p2m:theorem/c86c1ab6-d449-521d-a78a-c1e8bd1e65a8).
--
--   **Formalization Note.** `senderBelief ν p t h θ` is $\nu(\text{node}(\theta,t,h)\mid \text{senderInfo}(t,h))$. The nonemptiness hypothesis rules out types with $p(t)=0$, histories longer than $t+1$, and outcomes of probability zero in every state.
-- source:
--   arXiv:2601.05914v1 (Bayesian Persuasion with Selective Disclosure), Section 2 (p. 7) and Appendix A, Definition 3 (pp. 20-21): consistency conditions 2-3 of the PEBE

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

namespace SelectiveDisclosure

theorem senderBelief_naive {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ) (ν : ConditionalLaw (Play Θ))
    (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (t : ℕ) (h : Hist Θ) (hne : h ≠ [])
    (hSI : (Play.senderInfo p t h).Nonempty) (θ : Θ) :
    senderBelief ν p t h θ = naiveBelief E h θ := by sorry

end SelectiveDisclosure
