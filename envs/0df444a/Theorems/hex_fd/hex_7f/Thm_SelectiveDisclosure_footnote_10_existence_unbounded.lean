-- Prove2me | Theorems.hex_fd.hex_7f.Thm_SelectiveDisclosure_footnote_10_existence_unbounded
-- name    : SelectiveDisclosure.footnote_10_existence_unbounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:42:33.573125+00:00
-- url     : https://prove2.me/theorems/fd7fa201-0fd6-53b7-aed4-b9b86109199a
-- title:
--   Footnote 10(a), case $p(0)>0$ with unbounded support
-- statement:
--   This is the case of footnote 10 (existence half) where some sender type stops immediately and the type distribution has unbounded support.
--
--   Let $(\Theta,A,\pi_0,u^s,u^r)$ satisfy Assumption 1, and let $\sigma^*$ be the unique optimal experiment. Write $\underline u(\pi)=\min_{a\in A^*(\pi)}u^s(a)$ and $\bar u(\pi)=\max_{a\in A^*(\pi)}u^s(a)$. Suppose every belief $\pi$ induced by $\sigma^*$ is **strongly credible**:
--
--   $$
--   \bar u(\pi)\;\ge\;\underline u(\pi')\qquad\text{for every }\pi'\in\Delta(\Theta)\text{ with }\mathrm{supp}(\pi')\subseteq\mathrm{supp}(\pi).
--   $$
--
--   Let $p\in\Delta(\mathbb N)$ be a type distribution such that
--
--   1. $p(0)>0$, and
--   2. the support of $p$ is unbounded: for every $n$ there is $t\ge n$ with $p(t)>0$.
--
--   Then there is a PEBE $(\sigma^s,\alpha,\nu)$ of the selective-disclosure game with type distribution $p$ in which the sender's ex ante payoff equals the commitment payoff $\bar V(\pi_0)$.
--
--   This is one of the cases into which the existence statement of footnote 10 splits. The equilibrium has the sender run $\sigma^*$ and stop. After a deviation to another initial experiment, the sender reveals the state with a fully revealing experiment and conceals it with a state-dependent probability. These concealment probabilities and the receiver's reply at the deviation come from a continuation fixed point.
--
--   **Formalization Note.** The hypotheses $p(0)\ne 0$ and unbounded support are exactly those under which the constructed lexicographic conditional probability system pins the receiver's beliefs at every off-path information set to the designed values.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, footnote 10, Section 3.2, p. 10 (PDF 11); construction of the proof of Theorem 1, Appendix D

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

open MeasureTheory

namespace SelectiveDisclosure

theorem footnote_10_existence_unbounded {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    [Nonempty A] (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (hSC : ∀ π : Belief Θ, Induces σstar π → E.StronglyCredible (π : Θ → ℝ))
    (p : PMF ℕ) (hp0 : p 0 ≠ 0) (hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0) :
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E p σs α ν ∧ senderPayoff E p σs α = E.Vbar := by sorry

end SelectiveDisclosure
