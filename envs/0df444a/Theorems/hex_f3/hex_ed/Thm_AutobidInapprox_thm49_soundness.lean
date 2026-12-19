-- Prove2me | Theorems.hex_f3.hex_ed.Thm_AutobidInapprox_thm49_soundness
-- name    : AutobidInapprox.thm49_soundness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:00:41.609873+00:00
-- url     : https://prove2.me/theorems/f3edf413-c335-537d-8044-0cb4da29b896
-- title:
--   Welfare soundness of the Theorem 4.9 reduction: $\mathrm{Wel}\le\#\mathrm{sat}(z)+$ errors
-- statement:
--   This is the welfare soundness of the reduction behind Theorem 4.9: on the reduction instance built from a label CSP, every responsive learning sequence has average welfare at most the number of clauses some labeling satisfies, plus error terms. Item 3 of Definition 4.7 is read with a fixed responsiveness constant $c$.
--
--   **Setting.** Let a label CSP have $d$ variables with labels in $\Sigma$ and clause set $\mathcal C$. Consider its Theorem 4.9 reduction instance (Section 4.2, Table 5) with parameters
--
--   $$
--   \eta, K, \varepsilon > 0, \qquad 1+\varepsilon < M, \qquad \alpha \ge 0, \qquad \mu = \varepsilon^2 < 1, \qquad \beta \le \min\{\varepsilon^2, \eta M\} .
--   $$
--
--   Let $s > 0$ and $\lambda > 1$ satisfy
--
--   $$
--   1+cs = \frac{1+\varepsilon}{1-\mu}, \qquad (1+s)(1+\varepsilon) - \frac{1+\varepsilon}{M} \ge 1, \qquad \frac{\lambda M |\Sigma|}{K} < 1 .
--   $$
--
--   Let $(m^{(t)}, x^{(t)})_{t \le T}$ be an $(\alpha, \beta, \mu)$-approximate responsive learning sequence whose Item 3 holds with the constant $c$.
--
--   **Statement.** There is a labeling $z$ of the variables such that the average welfare satisfies
--
--   $$
--   \mathrm{Wel} \;\le\; \eta\, d\,(|\Sigma| M + K) \;+\; |\mathcal C|\Big((1+\varepsilon) + \frac{1+\varepsilon}{M} + E + \frac1T + s\Big) \;+\; (1+s)\Big(\frac{2d|\mathcal C|}{\lambda} + \frac{2|\mathcal C|}{M}\Big) \;+\; \#\mathrm{sat}(z),
--   $$
--
--   where
--
--   - $E = (1+s)(1+\varepsilon) - \frac{1+\varepsilon}{M} - 1 + 2\varepsilon + \alpha$ is the error of inequality (19);
--   - $\#\mathrm{sat}(z)$ is the number of clauses satisfied by $z$.
--
--   **Role.** This is the NO-case bound of the proof of Theorem 4.9 (pp. 34-36). The paper sets $\mu = \varepsilon^2$, $M = 1/\varepsilon$, $s = \Theta(\varepsilon)$, chooses $\eta$ so that the gadget term is $\varepsilon |\mathcal C|$, and lets $\lambda$ and $T$ be large. With these choices the bound becomes $|\mathcal C|(1 + O(\varepsilon)) + \mathrm{OPT}(\mathcal C)$. Each clause then contributes about $1$ plus whether it can be satisfied, so the welfare tracks the optimum of the CSP.
--
--   **Formalization Note.** The instance is `wcspInstance`. The hypothesis `h3` is Item 3 of `IsResponsive` with its constant fixed to `c`. Under the definition as written, `c` is chosen per sequence, and the bound then fails (`thm49_small_c_escape`).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 4.2 and Table 5 (p. 22), Corollary 4.4 (p. 20), proof of Theorem 4.9 (pp. 34-36)

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare soundness of the Theorem 4.9 reduction** (arXiv:2602.09110v1, proof of Theorem 4.9,
pp. 34-36, with Definition 4.7 Item 3 read with a fixed constant `c`). Let `μ = ε²`, `β ≤ ε²`,
`β ≤ ηM`, `1 + c s = (1 + ε)/(1 − μ)` with `s > 0`, `(1 + s)(1 + ε) − (1 + ε)/M ≥ 1`, `λ > 1` and
`λ M |Σ|/K < 1`. For every responsive learning sequence on the reduction instance whose Item 3 holds
with the constant `c`, there is a labeling `z` such that the average welfare is at most
`η d(|Σ|M + K) + |C| ((1+ε) + (1+ε)/M + E + 1/T + s) + (1 + s)(2d|C|/λ + 2|C|/M) + #sat(z)`, where
`E = (1+s)(1+ε) − (1+ε)/M − 1 + 2ε + α` is the error of (19) and `#sat(z)` is the number of clauses
satisfied by `z`. -/
theorem thm49_soundness (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε α β μ c s lam : ℝ) (hη : 0 < η) (hK : 0 < K)
    (hε : 0 < ε) (hεM : 1 + ε < M) (hμε : μ = ε ^ 2) (hμ : μ < 1) (hβε : β ≤ ε ^ 2)
    (hβη : β ≤ η * M) (hα : 0 ≤ α) (hs : 0 < s)
    (hcs : 1 + c * s = (1 + ε) / (1 - μ))
    (hcM : 1 ≤ (1 + s) * (1 + ε) - (1 + ε) / M) (hlam : 1 < lam)
    (hθ : lam * M * Fintype.card L / K < 1) (T : ℕ) (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
    (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ)
    (hresp : (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x)
    (h3 : ∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
      α * (T : ℝ) < (t₂ : ℝ) - t₁ →
      (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
        ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
      min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i) :
    ∃ z : Fin d → L, (wcspInstance d L ι cl η M K ε).seqWelfare T x ≤
      η * (d * (Fintype.card L * M + K)) +
        Fintype.card ι * ((1 + ε) + (1 + ε) / M +
          ((1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε + α) + 1 / (T : ℝ) + s) +
        (1 + s) * (2 * d * Fintype.card ι / lam + 2 * Fintype.card ι / M) +
        ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) := by
  sorry

end AutobidInapprox
