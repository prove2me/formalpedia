-- Prove2me | Theorems.hex_e3.hex_a5.Thm_MultiunitProphetEVT_theorem_6_10
-- name    : MultiunitProphetEVT.theorem_6_10
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:48.211015+00:00
-- url     : https://prove2.me/theorems/e3a5f1b9-130c-571d-a51c-28d689e7e71f
-- title:
--   Theorem 6.10 — prophet value asymptotics in the three domains (corrected: µ_{n,k} finite for large n)
-- statement:
--   Let $X_1,\dots,X_n$ be i.i.d. with law $F\in D_\gamma$, $k\ge1$, $\mu_{n,k}=E[\sum_{j=0}^{k-1}X_{n-j:n}]$, $x^*$ the right end-point, and assume $\mu_{n,k}$ is finite for all large $n$. Then as $n\to\infty$:
--   $$\mu_{n,k}=\begin{cases}\dfrac{\Gamma(k+1-\gamma)}{(1-\gamma)\Gamma(k)}\,F^{\leftarrow}(1-\tfrac1n)\,[1+o(1)], & \gamma\in(0,1),\\[4pt] k\,F^{\leftarrow}(1-\tfrac1n)+a_n\sum_{r=1}^k(-\psi(r))+o(a_n), & \gamma=0,\\[4pt] kx^*-\dfrac{\Gamma(k+1-\gamma)}{(1-\gamma)\Gamma(k)}\big(x^*-F^{\leftarrow}(1-\tfrac1n)\big)[1+o(1)], & \gamma<0,\end{cases}$$
--   with $\psi=\Gamma'/\Gamma$ and $a_n=F^{\leftarrow}(1-\frac1{en})-F^{\leftarrow}(1-\frac1n)$.
--
--   Differences from the source:
--   - correction: X_1, …, X_n i.i.d. with distribution F ∈ D_γ (no condition on the left tail) → ∀ᶠ n, the top-k sum is integrable under the product law (µ_{n,k} finite for large n); reason: for F ∈ D_γ with a heavy left tail, e.g. F(−x) = 1/log x for large x, E[X_{n:n}] = −∞ for every n and the display fails; the condition holds for the paper's model F over R+ (Sections 3–4, used in every application, PDF 20, 24) and for every F with finite mean; excluded cases: laws with µ_{n,k} not finite for infinitely many n
--   - encoding: o(a(n)) with a(n) the auxiliary function → o(a_n), a_n = U(en) − U(n); reason: a_n ∼ a(n) (p. A24, PDF 43), so o(a(n)) = o(a_n); the printed trailing 'x > 1' is a stray fragment
--   - encoding: x* the (possibly infinite) right end-point, γ < 0 line → ∀ xs, IsRightEndpoint μ xs → …; reason: for γ < 0 the end-point of F ∈ D_γ is finite, so xs exists and is unique
--   - encoding: f = c·g·[1 + o(1)] as n → ∞ → (f − c·g) =o[atTop] g; reason: the same statement: c ≠ 0, and o(g) at points where g = 0 forces f = 0 there
--   - encoding: F←(1 − 1/n) → U μ n = sInf {x | 1 − 1/n ≤ cdf μ x}; reason: the paper's infimum for n ≥ 2 (level in (0,1)); only large n matter in atTop limits
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Theorem 6.10, p. 16 (PDF 16)

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
import Definitions.hex_35.hex_8f.Def_MultiunitProphetEVT_Digamma

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-- **Theorem 6.10** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Theorem 6.10, p. 16 (PDF 16)). Let `X_1, …, X_n` be i.i.d. with
distribution `F ∈ D_γ`, `k ≥ 1`, `µ_{n,k} = E[∑_{j=0}^{k−1} X_{n−j:n}]`, `x*` the right end-point.
Then, as `n → ∞`:
* `γ ∈ (0, 1)`: `µ_{n,k} = Γ(k + 1 − γ)/((1 − γ) Γ(k)) · F←(1 − 1/n) [1 + o(1)]`;
* `γ = 0`: `µ_{n,k} = k F←(1 − 1/n) + a_n ∑_{r=1}^k (−ψ(r)) + o(a_n)`,
  `a_n = F←(1 − 1/(en)) − F←(1 − 1/n)`, `ψ = Γ'/Γ`;
* `γ < 0`: `µ_{n,k} = k x* − Γ(k + 1 − γ)/((1 − γ) Γ(k)) · (x* − F←(1 − 1/n)) [1 + o(1)]`.

**Formalization Note.**
* Correction: `µ_{n,k}` is assumed to be a finite number for all large `n` (the top-`k` sum is
  integrable under the product law, `hfin`). The printed theorem places no condition on the left
  tail of `F`, and for a law whose left tail is heavy (e.g. `F(−x) = 1/log x` for large `x`)
  `E[X_{n:n}] = −∞` for every `n`, so the display fails. `hfin` holds for the paper's model
  (`F` over `ℝ₊`, used throughout Sections 3–4) and for every `F` with finite mean.
* `[1 + o(1)]` is encoded as `f − c·g = o(g)`; the `γ = 0` line's `o(a(n))` is `o(a_n)` because
  `a_n ∼ a(n)` (p. A24, PDF 43). The printed trailing "x > 1" is a stray fragment.
* `F←(1 − 1/(en))` is `U μ (exp 1 * n)`; `ψ` is `digamma`.
* For `γ < 0` the end-point is finite (implied by `F ∈ D_γ`); it is the `xs` with
  `IsRightEndpoint μ xs`. `γ ≥ 1` is covered by none of the three printed lines. -/
theorem theorem_6_10 (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (k : ℕ) (hk : 1 ≤ k)
    (hfin : ∀ᶠ n : ℕ in atTop,
      Integrable (fun x : Fin n → ℝ => topKSum k x) (Measure.pi fun _ : Fin n => μ)) :
    (γ ∈ Ioo (0 : ℝ) 1 →
      (fun n : ℕ => prophetVal μ n k -
          Real.Gamma ((k : ℝ) + 1 - γ) / ((1 - γ) * Real.Gamma k) * U μ n)
        =o[atTop] (fun n : ℕ => U μ n)) ∧
    (γ = 0 →
      (fun n : ℕ => prophetVal μ n k - k * U μ n -
          (U μ (Real.exp 1 * n) - U μ n) * ∑ r ∈ Finset.Icc 1 k, (-digamma r))
        =o[atTop] (fun n : ℕ => U μ (Real.exp 1 * n) - U μ n)) ∧
    (γ < 0 → ∀ xs : ℝ, IsRightEndpoint μ xs →
      (fun n : ℕ => prophetVal μ n k -
          (k * xs - Real.Gamma ((k : ℝ) + 1 - γ) / ((1 - γ) * Real.Gamma k) * (xs - U μ n)))
        =o[atTop] (fun n : ℕ => xs - U μ n)) := by sorry

end MultiunitProphetEVT
