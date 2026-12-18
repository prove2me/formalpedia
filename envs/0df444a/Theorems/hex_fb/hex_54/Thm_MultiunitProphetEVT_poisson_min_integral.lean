-- Prove2me | Theorems.hex_fb.hex_54.Thm_MultiunitProphetEVT_poisson_min_integral
-- name    : MultiunitProphetEVT.poisson_min_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:42:57.422795+00:00
-- url     : https://prove2.me/theorems/fb549a7a-d34a-59fc-a3e2-eada4df95f81
-- title:
--   $\int_0^\infty\mathbb E[\min(k,\mathrm{Poi}(t^{-1/\gamma}))]\,dt=\frac{\Gamma(k+1-\gamma)}{(1-\gamma)\Gamma(k)}$
-- statement:
--   Fix $\gamma\in(0,1)$ and an integer $k\ge1$. For $\lambda\ge0$ write
--
--   $$g_k(\lambda)=\mathbb E\big[\min(k,\Pi_\lambda)\big]=k-\sum_{m=0}^{k-1}(k-m)\,e^{-\lambda}\frac{\lambda^m}{m!},$$
--
--   where $\Pi_\lambda$ is a Poisson random variable with mean $\lambda$. Then
--
--   $$\int_0^\infty g_k\big(t^{-1/\gamma}\big)\,dt=\frac{\Gamma(k+1-\gamma)}{(1-\gamma)\,\Gamma(k)} .$$
--
--   This is the constant in the first line of Theorem 6.10. In the Fréchet case, $\mu_{n,k}/F^{\leftarrow}(1-1/n)=\int_0^\infty\mathbb E[\min(k,N_n(t))]\,dt$, where $N_n(t)\sim\mathrm{Bin}(n,\bar F(U(n)t))$ converges to a Poisson variable with mean $t^{-1/\gamma}$. The integral therefore equals $\sum_{r=1}^k\mathbb E[\Gamma_r^{-\gamma}]=\sum_{r=1}^k\Gamma(r-\gamma)/\Gamma(r)$, which Lemma C.5 sums to the closed form.
--
--   **Formalization Note.** The integral is over $(0,\infty)$, and $g_k$ is written in its finite form.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Theorem 6.10, first line (PDF p. 16) and Appendix C.9, proof of Theorem 6.10, Case 1 (PDF pp. 41-42): E[Γ_r^{−γ}] = Γ(r−γ)/Γ(r) and µ_{n,k} = U(n) Σ_{r=1}^k Γ(r−γ)/Γ(r) [1+o(1)]; the sum is evaluated by Lemma C.5 (PDF p. A19).

import Mathlib

namespace MultiunitProphetEVT

open MeasureTheory Set

/-- **Poisson limit integral.** For `γ ∈ (0, 1)` and `k ≥ 1`,
`∫_0^∞ E[min(k, Poi(t^{-1/γ}))] dt = Γ(k + 1 − γ)/((1 − γ) Γ(k))`, where
`E[min(k, Poi(λ))] = k − Σ_{m<k} (k − m) e^{−λ} λ^m/m!`. -/
theorem poisson_min_integral (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (k : ℕ) (hk : 1 ≤ k) :
    ∫ t in Ioi 0, ((k : ℝ) - ∑ m ∈ Finset.range k, ((k : ℝ) - m) *
        Real.exp (-(t ^ (-1 / γ))) * (t ^ (-1 / γ)) ^ m / (m.factorial : ℝ)) =
      Real.Gamma ((k : ℝ) + 1 - γ) / ((1 - γ) * Real.Gamma k) := by sorry

end MultiunitProphetEVT
