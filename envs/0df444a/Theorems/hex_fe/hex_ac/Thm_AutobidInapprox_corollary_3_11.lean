-- Prove2me | Theorems.hex_fe.hex_ac.Thm_AutobidInapprox_corollary_3_11
-- name    : AutobidInapprox.corollary_3_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:27.617037+00:00
-- url     : https://prove2.me/theorems/feac8a0c-0519-55a9-beab-85b63f7592ce
-- title:
--   Corollary 3.11 — logarithmic inapproximability of the revenue-optimal equilibrium
-- statement:
--   There is a constant $c>0$ and a threshold $s>0$ such that, with $n$ autobidders, $k$ items and $\rho=\max\big(1,(\log(nk))^c\big)$, it is NP-hard to distinguish plain instances having an autobidding equilibrium with revenue at least $\rho s$ from those all of whose autobidding equilibria have revenue below $s$. Hence approximating the revenue-optimal autobidding equilibrium within a factor $\log^{\Omega(1)}(nk)$ is NP-hard.
--
--   Differences from the source:
--   - encoding: "it is NP-hard to compute an autobidding equilibrium that approximates the optimal one within a factor ρ" → EqApproxHard: there is s > 0 such that the promise problem (some equilibrium has objective ≥ max(1, ρ)·s) vs (every equilibrium has objective < s) is NP-hard under Karp reductions (published CookPvsNP); reason: the paper's reductions prove exactly this gap (completeness via (8)/Lemma 3.13, soundness via (7)/(9)); an algorithm returning an equilibrium with objective ≥ OPT/ρ decides it
--   - encoding: an autobidding instance (N = [n], S = [k], values v_ij, bound M) given to an algorithm → Code: n ≥ 1, k, rational M ≥ 1, nonnegative rational values, written in self-delimiting binary; no reserve prices; reason: NP-hardness needs a finite encoding; the reduction outputs rational data
--   - reading: factor log^{Ω(1)}(nk) → factor max(1, (log(nk))^c) for one exponent c > 0 fixed before the instances; reason: Ω(1) in the exponent is a positive constant; max(1, ·) covers the small instances with log(nk) < 1, where a factor below 1 has no meaning
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Corollary 3.11, p. 15 (PDF 17)

import Mathlib
import Definitions.hex_63.hex_4f.Def_AutobidInapprox_Problems

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Corollary 3.11** (arXiv:2602.09110v1, p. 15). Computing an autobidding equilibrium that
approximates the revenue-optimal one within some logarithmic factor `log^{Ω(1)}(nk)` is NP-hard:
there is an exponent `c > 0` such that, with `n` autobidders and `k` items and the factor
`max(1, (log(nk))^c)`, the revenue gap problem is NP-hard. -/
theorem corollary_3_11 :
    ∃ c : ℝ, 0 < c ∧
      EqApproxHard Code.Valid .revenue (fun code => Real.log ((code.n : ℝ) * code.k) ^ c) := by sorry

end AutobidInapprox
