-- Prove2me | Theorems.hex_f6.hex_e6.Thm_MultiunitProphetEVT_theorem_3_1
-- name    : MultiunitProphetEVT.theorem_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:40.47348+00:00
-- url     : https://prove2.me/theorems/f6e6ed4c-cd4d-5b0e-9906-1df607031280
-- title:
--   Theorem 3.1 — exact asymptotic competitive ratio of the optimal online policy (corrected: non-degenerate extreme value condition)
-- statement:
--   Let $F$ be a distribution over $\mathbb R_+$ with finite mean that lies in the max-domain of attraction $D_\gamma$ ($\gamma\in\mathbb R$). Then for every $k\ge1$ the ratio $V^{dp}(n,k)/\mu_{n,k}$ converges as $n\to\infty$, and
--   $$ACR_k(F)=\lim_{n\to\infty}\frac{V^{dp}(n,k)}{\mu_{n,k}}=\begin{cases}(1-\gamma)^{1-\gamma}\,\dfrac{v_k\,\Gamma(k)}{\Gamma(k+1-\gamma)}, & \gamma\in(0,1),\\[4pt] 1, & \text{otherwise},\end{cases}$$
--   where (for $\gamma\in(0,1)$) $v_1=1$ and, for $k>1$, $v_k-v_{k-1}$ is the unique positive solution $x$ of $x^{1/\gamma}+v_{k-1}x^{1/\gamma-1}-1=0$; the existence and uniqueness of these roots is part of the claim. The "otherwise" case includes $\gamma\le0$ and $\gamma=1$ with finite mean.
--
--   Differences from the source:
--   - encoding: F a distribution over R+ → μ a probability measure on ℝ with μ(−∞, 0) = 0; reason: Lean convention; the same laws
--   - correction: F satisfies the extreme value condition (Definition 2.1: (M_n − b_n)/a_n converges in distribution) with index γ → InD μ (evdCDF γ): a_n > 0 and F^n(a_n x + b_n) → G_γ(x) for every x; reason: Definition 2.1 as printed omits non-degeneracy and a_n > 0, so every F satisfies it (b_n = 0, a_n → ∞ gives the limit δ_0) and 'the extreme value index γ' is undefined; the paper's own eqs. (2)–(3) and the class D_γ (PDF 5) fix the intended reading; no law with a non-degenerate limit is excluded (the location-scale family is absorbed into a_n, b_n)
--   - encoding: no finite-mean hypothesis in the statement (V^dp, µ_{n,k}, V^ce read as numbers) → Integrable (fun x => x) μ; reason: excludes only laws with E[X] = ∞, for which V^dp(n,k), V^ce(n,k) and µ_{n,k} are +∞ and the quantities in the statement are undefined (Bochner's integral would return 0)
--   - encoding: ACR_k(F) = lim_n V^dp(n,k)/µ_{n,k} given by (6) → Tendsto (fun n => dpVal μ n k / prophetVal μ n k) atTop (nhds value); reason: Lean convention: existence of the limit and its value
--   - encoding: {v_k} obtained recursively as in Theorem 3.1 → ∃ v, IsVSeq γ v ∧ …; reason: IsVSeq determines v_k for every k ≥ 1 (v_1 = 1, v_k − v_{k−1} the unique positive root), so ∃ is the same as 'the sequence'; existence and uniqueness of the roots become part of the claim, as in the source
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Theorem 3.1, p. 6 (PDF 6)

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
import Definitions.hex_e2.hex_a3.Def_MultiunitProphetEVT_VSeq

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **Theorem 3.1** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Theorem 3.1, p. 6 (PDF 6)). Let `F` be a distribution over `ℝ₊`
(with finite mean) in the max-domain of attraction `D_γ`. Then for every `k ≥ 1` the optimal
asymptotic competitive ratio `ACR_k(F) = lim_n V^dp(n, k)/µ_{n,k}` exists and equals
`(1 − γ)^{1−γ} v_k Γ(k)/Γ(k + 1 − γ)` if `γ ∈ (0, 1)` and `1` otherwise, where `v_1 = 1` and
`v_k − v_{k−1}` is the unique positive root of `x^{1/γ} + v_{k−1} x^{1/γ−1} − 1 = 0`.

**Formalization Note.**
* `F` is a probability measure `μ` on `ℝ` with `μ(−∞, 0) = 0` (a distribution over `ℝ₊`).
* "Satisfies the extreme value condition with index `γ`" is `InD μ (evdCDF γ)`: `a_n > 0` and
  `F^n(a_n x + b_n) → G_γ(x)` (eqs. (2)–(3), p. 5). Definition 2.1 as printed omits the
  non-degeneracy of the limit and is vacuous (`b_n = 0`, `a_n → ∞` always gives a degenerate
  limit); the paper's own (2)–(3) and "D_γ" give this reading.
* Finite mean (`Integrable id μ`) excludes exactly the laws for which `V^dp` and `µ_{n,k}` are
  `+∞` (then the ratio is undefined); it holds automatically for `γ < 1`.
* `ACR_k(F) = L` is encoded as `V^dp(n, k)/µ_{n,k} → L` (existence of the limit and its value).
* The `γ ∈ (0, 1)` clause asserts the existence of the sequence `v` (`IsVSeq`), which includes the
  existence and uniqueness of every positive root.
* The "otherwise" clause covers every `γ ∉ (0, 1)` for which `F` has finite mean: `γ ≤ 0` and
  `γ = 1` with finite mean (`γ > 1` forces an infinite mean). -/
theorem theorem_3_1 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (γ : ℝ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    (γ ∈ Ioo (0 : ℝ) 1 → ∃ v : ℕ → ℝ, IsVSeq γ v ∧ ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n : ℕ => dpVal μ n k / prophetVal μ n k) atTop
        (nhds ((1 - γ) ^ (1 - γ) * v k * Real.Gamma k / Real.Gamma (k + 1 - γ)))) ∧
    (γ ∉ Ioo (0 : ℝ) 1 → ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n : ℕ => dpVal μ n k / prophetVal μ n k) atTop (nhds 1)) := by sorry

end MultiunitProphetEVT
