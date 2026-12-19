-- Prove2me | Theorems.hex_dc.hex_78.Thm_HumanAIProd_lemma_B_4
-- name    : HumanAIProd.lemma_B_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:14.120585+00:00
-- url     : https://prove2.me/theorems/dc787778-2c5b-5287-98c7-45873199feff
-- title:
--   Lemma B.4 — the auxiliary function H_m is increasing on I_m
-- statement:
--   Setting of Theorem 1: $p$ of the Section 2 class, $c(e)=\gamma e$, $h(s,a)=b(s)+w_1(s)w_2(a)$ with $b,w_1,w_2\ge0$ (weakly) increasing and differentiable (and $h$ satisfying the Section 2 assumptions), $\lambda$ an increasing concave differentiable transition function, $\mu>0$ and a skill set $S$. For every $m\in[N-1]$ the function
--   $$H_m(a)=\frac{\sum_{k=1}^m\frac{A_{k,m}(a)}{\mu^{k-1}}\sum_{j=k}^m\frac{\lambda'(x^\star-h(s_j,a))\,w_1(s_j)}{\lambda(x^\star-h(s_j,a))}}{\sum_{k=1}^m\frac{A_{k,m}(a)}{\mu^{k-1}}+\sum_{k=m+1}^N\frac{B_{k,m}}{\mu^{k-1}}}$$
--   is (strictly) increasing on $I_m$.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - encoding: S = (s₁ < s₂ < ⋯ < s_N) ∈ 𝒮, skills s ≥ 0 → N ≥ 1 and s : ℕ → ℝ used at indices 1, …, N with 0 ≤ s₁ < ⋯ < s_N; reason: the same skill sets
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
--   - encoding: I_m = [(g(s_{m+1}))⁺, (g(s_m))⁺), I₀ = [(g(s₁))⁺, ∞), I_N = [0, (g(s_N))⁺) with h(s, g(s)) = x⋆ → I_m = {a ≥ 0 : h(s_m, a) < x⋆ ≤ h(s_{m+1}, a)}, I₀ = {a ≥ 0 : x⋆ ≤ h(s₁, a)}, I_N = {a ≥ 0 : h(s_N, a) < x⋆}; reason: the same sets for h continuous and increasing in a; this also fixes g(s) = +∞ when h(s, ·) never reaches x⋆
--   - reading: Theorem 1 / Proposition 3.6 / Lemmas 3.5, B.4: h(s, a) = b(s) + w₁(s)w₂(a) with b, w₁, w₂ ≥ 0 increasing and differentiable → the same, together with the Section 2 standing assumption that h is ≥ 0, increasing and differentiable in s and in a (IsInteraction); reason: the Section 2 assumption on h (p. 5) governs the whole paper; footnote 5 uses it
--   - encoding: H_m(a) = (∑_k A'_{k,m}(a)/μ^{k−1} / w₂'(a)) / D(a) (p. 31) → the division-free form of the second display on p. 32; reason: A'_{k,m} = A_{k,m} ∑_{j≥k} λ'(x⋆ − h(s_j, a)) w₁(s_j) w₂'(a)/λ(x⋆ − h(s_j, a)), so the two agree wherever w₂'(a) ≠ 0, where the paper's expression is defined; at zeros of w₂' (possible for increasing w₂) the paper's quotient is undefined and the Lean function is its continuous extension
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Lemma B.4, p. 31

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

/-- Lemma B.4 (arXiv:2605.11350v2, p. 31). For `h(s, a) = b(s) + w₁(s) w₂(a)` and every
`m ∈ [N − 1]`, the auxiliary function `H_m` of Appendix B.5 is increasing on `I_m`. (`Hfun` is the
division-free form of `H_m` on p. 32; it equals the paper's `H_m` wherever `w₂'(a) ≠ 0`.) -/
theorem lemma_B_4 (p b w1 w2 lam : ℝ → ℝ) (γ μ : ℝ) (N : ℕ) (s : ℕ → ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hh : IsInteraction (fun s a => b s + w1 s * w2 a))
    (hb : IsFactor b) (hw1 : IsFactor w1) (hw2 : IsFactor w2)
    (hlam : IsTransition lam) (hμ : 0 < μ) (hS : IsSkillSet N s)
    (m : ℕ) (hm1 : 1 ≤ m) (hmN : m < N) :
    StrictMonoOn (Hfun (fun s a => b s + w1 s * w2 a) w1 lam (xstar p γ) μ N s m)
      (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m) := by sorry

end HumanAIProd
