-- Prove2me | Theorems.hex_e2.hex_35.Thm_PersuasionStopping_theorem_1_sufficiency
-- name    : PersuasionStopping.theorem_1_sufficiency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:46:17.493485+00:00
-- url     : https://prove2.me/theorems/e235f381-6409-5771-95bf-13e7331f1c8b
-- title:
--   Theorem 1 (sufficiency): FOC, (OC-C) and complementary slackness imply optimality in (R)
-- statement:
--   This is the sufficiency half of the first-order characterization (Theorem 1 of the source).
--
--   Consider the finite-state persuasion model $(\Theta,\bar T,\mu_0,U,V)$ under the standing assumptions: $U,V$ are bounded and Borel on $\Delta(\Theta)\times[0,\bar T]$, $U(\cdot,t)$ is convex and $U(\mu,\cdot)$ is weakly decreasing. Let $f\in\Delta_{\mu_0}$ be a distribution of (stopping belief, stopping time) with mean $\mu_0$. Let $\Lambda$ be a finite positive measure on $T^\circ=[0,\bar T)$, let $a\in\mathbb R^\Theta$, and let $\gamma$ be a $\Lambda$-integrable selection such that $\gamma(\tau)$ is a subgradient, on the nonnegative orthant, of the degree-1 homogeneous extension of $U(\cdot,\tau)$ at the unnormalized continuation belief $\int_{y>\tau}\mu\,f(d\mu,dy)$. Suppose that
--
--   1. (FOC) $\ l_{f,\Lambda}(\mu,t)\le a\cdot\mu$ on $\Delta(\Theta)\times T$, with equality at every support point of $f$, where
--   $$l_{f,\Lambda}(\mu,t)=V(\mu,t)+\Lambda([0,t))\,U(\mu,t)-\Big(\int_{[0,t)}\gamma\,d\Lambda\Big)\cdot\mu ;$$
--   2. $f$ satisfies the conditional obedience constraint (OC-C);
--   3. complementary slackness holds: the obedience slack $G(f)$ is $\Lambda$-integrable and $L(f,\Lambda)=\mathbb E_f[V]$.
--
--   Then $f$ solves the relaxed problem (R): it is feasible, and $\mathbb E_{f'}[V]\le\mathbb E_f[V]$ for every feasible $f'$.
--
--   This is the verification tool behind every closed-form solution in the source: exhibiting a multiplier $\Lambda$ that satisfies the concavification condition certifies optimality.
--
--   **Formalization Note.** The statement is the first conjunct of the mission goal `PersuasionStopping.theorem_1`; that goal as a whole is false because of its necessity half (see the mission discussion).
-- source:
--   Koh, Sanguanmoo & Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, https://arxiv.org/abs/2406.12278v4, Theorem 1 (sufficiency half), pp. 7-8; proof in Appendix B.1, p. 33

import Mathlib
import Definitions.hex_06.hex_78.Def_PersuasionStopping_Model

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

theorem theorem_1_sufficiency {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ)
    (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (a : Θ → ℝ)
    (γ : ℝ → Θ → ℝ) (hf : M.InDeltaMu0 f) (hΛ : M.IsMultiplier Λ) (hγ : M.IsSelection f Λ γ)
    (hfoc : M.FOC f Λ γ a) (hocc : M.OCC f) (hcs : M.ComplSlack f Λ) : M.SolvesR f := by sorry

end PersuasionStopping
