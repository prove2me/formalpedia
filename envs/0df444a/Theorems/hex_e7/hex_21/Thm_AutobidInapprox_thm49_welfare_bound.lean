-- Prove2me | Theorems.hex_e7.hex_21.Thm_AutobidInapprox_thm49_welfare_bound
-- name    : AutobidInapprox.thm49_welfare_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:24:43.846609+00:00
-- url     : https://prove2.me/theorems/e7215601-fb57-5624-b528-0bbed8120a51
-- title:
--   Soundness bound in the proof of Theorem 4.9: welfare at most $|\mathcal C|+\mathrm{OPT}(\mathcal C)+\Theta(\varepsilon)|\mathcal C|$
-- statement:
--   This is the soundness conclusion of the proof of Theorem 4.9 (p. 36, last display). It bounds the average welfare of any responsive learning sequence by the number of clauses plus the maximum number of satisfiable clauses, up to $\Theta(\varepsilon)|\mathcal C|$.
--
--   Let $\mathcal C$ be the finite set of clauses, $\varepsilon\ge 0$, $M>0$, $\delta'\in\mathbb R$, and let $D=d(|\Sigma|M+K)>0$ be the total value scale of the label assignment gadgets. Choose $\eta=\varepsilon|\mathcal C|/D$, as in the proof. Let $T\ge 1$ be the number of rounds and $\mathcal T_{\rm sound}$ a set of at most $T$ sound rounds. For each sound round $t$ and clause $C$, let $\mathbb 1_t(C)$ indicate that $C$ contains a label with multiplier at least $2$, and assume
--   $$\sum_{C\in\mathcal C}\mathbb 1_t(C)\le\mathrm{OPT}(\mathcal C),\qquad \mathrm{OPT}(\mathcal C)\ge 0 .$$
--   For each clause $C$, let $\bar x_C\le 1$ be the average fraction of the incumbent clause item won by the clause autobidder, and assume (19) holds in the form
--   $$\bar x_C\ \ge\ 1-\frac1T\sum_{t\in\mathcal T_{\rm sound}}\mathbb 1_t(C)-\delta' .$$
--   If the average welfare satisfies
--   $$\frac1T\sum_{t}\mathrm{LWel}(\boldsymbol x^{(t)})\le \eta D+\sum_{C\in\mathcal C}\Bigl[(1+\varepsilon)+(1-\bar x_C)+\bar x_C\frac{1+\varepsilon}{M}\Bigr],$$
--   then
--   $$\frac1T\sum_{t}\mathrm{LWel}(\boldsymbol x^{(t)})\ \le\ \varepsilon|\mathcal C|+|\mathcal C|\Bigl(1+\varepsilon+\delta'+\frac{1+\varepsilon}{M}\Bigr)+\mathrm{OPT}(\mathcal C).$$
--
--   With $M=1/\varepsilon$ and $\delta'=\Theta(\varepsilon)$, the right-hand side is $|\mathcal C|+\mathrm{OPT}(\mathcal C)+|\mathcal C|\,\Theta(\varepsilon)$, the paper's bound. Feige's gap (Theorem 4.2) then gives the factor $2e/(2e-1)-\varepsilon$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, p. 36 (last display: (1/T) sum LWel <= eta(d(|Sigma|M+K)) + (1+eps)|C| + ... <= |C| + (1/T) sum_{t in Tsound} sum_C 1(...) + |C| Theta(eps), with eta = eps|C|/(d(|Sigma|M+K)))

import Mathlib

namespace AutobidInapprox

/-- **Soundness bound of Theorem 4.9** (arXiv:2602.09110v1, proof of Theorem 4.9, p. 36, last
display). Suppose the average welfare is at most the label-gadget term `η d(|Σ|M + K)` plus the
clause-gadget welfare `Σ_C [(1+ε) + (1 − x̄_C) + x̄_C (1+ε)/M]`, where each average win fraction
`x̄_C ≤ 1` obeys (19) in the form `x̄_C ≥ 1 − h_C − δ'` with `h_C = (1/T) Σ_{t ∈ T_sound} 𝟙_t(C)`
the fraction of sound rounds in which `C` is hit, and in each sound round at most `OPT(𝒞) ≥ 0`
clauses are hit. With `η = ε|𝒞|/(d(|Σ|M + K))`, the average welfare is at most
`ε|𝒞| + |𝒞|(1 + ε + δ' + (1+ε)/M) + OPT(𝒞)`. -/
theorem thm49_welfare_bound {C : Type} [Fintype C] (ε δ' M η D : ℝ) (T : ℕ) (hT : 1 ≤ T)
    (hε : 0 ≤ ε) (hM : 0 < M) (hD : 0 < D) (hη : η = ε * Fintype.card C / D)
    (xbar : C → ℝ) (hx1 : ∀ c, xbar c ≤ 1) (Ts : Finset ℕ) (hTsT : (Ts.card : ℝ) ≤ T)
    (ind : ℕ → C → ℝ) (OPT : ℝ) (hOPT : 0 ≤ OPT) (hsound : ∀ t ∈ Ts, ∑ c, ind t c ≤ OPT)
    (h19 : ∀ c, 1 - (1 / (T : ℝ)) * ∑ t ∈ Ts, ind t c - δ' ≤ xbar c)
    (avgWel : ℝ)
    (hwel : avgWel ≤ η * D + ∑ c, ((1 + ε) + (1 - xbar c) + xbar c * ((1 + ε) / M))) :
    avgWel ≤ ε * Fintype.card C + Fintype.card C * (1 + ε + δ' + (1 + ε) / M) + OPT := by
  sorry

end AutobidInapprox
