-- Prove2me | Theorems.hex_e0.hex_d4.Thm_HumanAIProd_proposition_D_2
-- name    : HumanAIProd.proposition_D_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:55:25.251483+00:00
-- url     : https://prove2.me/theorems/e0d4831f-8633-5e76-bcb5-5dfc2c95af2b
-- title:
--   Proposition D.2 — constant verification accuracy: e⋆_v decreasing in s and in q
-- statement:
--   Let $p$ be a concave production function (Section 2 class), $c(e)=\gamma e$, $h(s,a)=s+a$, and let the verification accuracy be constant, $v(s)=v_0\in[1/2,1]$. The expected effort of a Bayesian signal follower $e^\star_v(s,\bar a,q)$ is (weakly) decreasing in $s\ge0$ (for all $\bar a\ge0$, $q\in[0,1]$) and in $q\in[0,1]$ (for all $s,\bar a\ge0$).
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - reading: the reliability q (Section 2: q ∈ [0, 1]; posteriors of Definition 5.1) → q ∈ [0, 1]; reason: the result fixes no range; at q ∈ {0, 1} with v = 1 a posterior is 0/0 exactly when its signal probability is 0, so the expected effort is well defined
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition D.2, p. 41

import Definitions.hex_f4.hex_d7.Def_HumanAIProd_Literacy

namespace HumanAIProd

open Set

/-- Proposition D.2 (arXiv:2605.11350v2, p. 41). For a concave production function `p`,
`c(e) = γe`, `h(s, a) = s + a` and a constant verification accuracy `v(s) = v₀ ∈ [1/2, 1]`, the
expected effort `e⋆_v(s, ā, q)` is (weakly) decreasing in `s ≥ 0` and in `q ∈ [0, 1]`. -/
theorem proposition_D_2 (p : ℝ → ℝ) (γ v0 : ℝ) (hγ : 0 < γ) (hp : IsProductionFn p γ)
    (hv0 : 1 / 2 ≤ v0) (hv1 : v0 ≤ 1) :
    (∀ abar q, 0 ≤ abar → 0 ≤ q → q ≤ 1 →
        AntitoneOn (fun s => effortV p γ (fun _ => v0) s abar q) (Ici 0)) ∧
      (∀ s abar, 0 ≤ s → 0 ≤ abar →
        AntitoneOn (fun q => effortV p γ (fun _ => v0) s abar q) (Icc 0 1)) := by sorry

end HumanAIProd
