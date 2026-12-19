-- Prove2me | Theorems.hex_ed.hex_b9.Thm_AutobidInapprox_thm49_soundness_params
-- name    : AutobidInapprox.thm49_soundness_params
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:01:12.885955+00:00
-- url     : https://prove2.me/theorems/edb9ca89-ca8b-51c6-8146-e9ff7db2932e
-- title:
--   Theorem 4.9 soundness with the paper's parameters: $\mathrm{Wel}\le\mathrm{OPT}+|C|(1+O(\varepsilon)+\alpha+1/T)$
-- statement:
--   This is the NO-case welfare bound of Theorem 4.9 with the parameter choices of the proof (pp. 35-36). Item 3 of Definition 4.7 is read with a fixed responsiveness constant $c$.
--
--   **Setting.** Take a label CSP with $d \ge 1$ variables, label set $\Sigma$ with $|\Sigma| \ge 2$, and clause set $\mathcal C$ with $|\mathcal C| \ge 1$. Let $0 < \varepsilon < 1/2$, and let $c > 0$ satisfy $c\varepsilon \le 1$. Choose the parameters as in the paper:
--
--   $$
--   M = \frac1\varepsilon, \qquad \lambda = \frac{2d}{\varepsilon}, \qquad K = \frac{\lambda M(|\Sigma|-1)}{\varepsilon}, \qquad \eta = \frac{\varepsilon |\mathcal C|}{d(|\Sigma| M + K)},
--   $$
--
--   $$
--   \beta = \min\{\varepsilon^2, \eta M\}, \qquad \mu = \varepsilon^2, \qquad 1 + cs = \frac{1+\varepsilon}{1-\varepsilon^2}\quad\Big(\text{so } s = \frac{\varepsilon}{c(1-\varepsilon)}\Big).
--   $$
--
--   Let $\alpha \ge 0$, and let $(m^{(t)}, x^{(t)})_{t\le T}$ be an $(\alpha,\beta,\mu)$-approximate responsive learning sequence on the Theorem 4.9 reduction instance whose Item 3 holds with the constant $c$.
--
--   **Statement.** Some labeling $z$ satisfies
--
--   $$
--   \mathrm{Wel} \;\le\; \#\mathrm{sat}(z) + |\mathcal C|\Big(1 + 4\varepsilon + \varepsilon(1+\varepsilon) + \frac{2\varepsilon}{c(1-\varepsilon)} + \alpha + \frac1T + s + 3\varepsilon(1+s)\Big),
--   $$
--
--   where $\#\mathrm{sat}(z)$ is the number of clauses satisfied by $z$.
--
--   **Role.** Since $s = \Theta(\varepsilon)$ for a fixed $c$, the bound reads $\mathrm{Wel} \le \mathrm{OPT}(\mathcal C) + |\mathcal C|(1 + O(\varepsilon) + \alpha + 1/T)$. This is the soundness half of the welfare gap in Theorem 4.9. Combined with the completeness value of about $(2+\varepsilon)|\mathcal C|$ for satisfiable instances, it yields the inapproximability ratio when the CSP is hard to approximate.
--
--   **Formalization Note.** The instance is `wcspInstance`, and the hypothesis `h3` is Item 3 of `IsResponsive` with its constant fixed to `c`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, parameter choices and final welfare display (pp. 35-36)

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare soundness of the Theorem 4.9 reduction with the paper's parameters**
(arXiv:2602.09110v1, proof of Theorem 4.9, pp. 35-36, with Definition 4.7 Item 3 read with a fixed
constant `c`). Take a label CSP with `d ≥ 1` variables, `|Σ| ≥ 2` labels and `|C| ≥ 1` clauses, and
`0 < ε < 1/2`. Choose `M = 1/ε`, `λ = 2d/ε`, `K = λM(|Σ| − 1)/ε`, `η = ε|C|/(d(|Σ|M + K))`,
`β = min{ε², ηM}`, `μ = ε²`, a constant `c > 0` with `cε ≤ 1` and `s` with
`1 + cs = (1 + ε)/(1 − ε²)` (so `s = ε/(c(1 − ε))`). For every responsive learning sequence on the
reduction instance whose Item 3 holds with the constant `c`, some labeling `z` satisfies
`Wel ≤ #sat(z) + |C| (1 + 4ε + ε(1+ε) + 2ε/(c(1−ε)) + α + 1/T + s + 3ε(1 + s))`. -/
theorem thm49_soundness_params (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (hd : 1 ≤ d) (hS : 2 ≤ Fintype.card L) (hC : 1 ≤ Fintype.card ι)
    (cl : ι → Finset (Fin d × L)) (ε c s α : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) (hc : 0 < c)
    (hcε : c * ε ≤ 1) (hcs : 1 + c * s = (1 + ε) / (1 - ε ^ 2)) (hα : 0 ≤ α)
    (M lam K η β μ : ℝ) (hM : M = 1 / ε) (hlam : lam = 2 * d / ε)
    (hK : K = lam * M * (Fintype.card L - 1) / ε)
    (hη : η = ε * Fintype.card ι / (d * (Fintype.card L * M + K)))
    (hβ : β = min (ε ^ 2) (η * M)) (hμ : μ = ε ^ 2) (T : ℕ)
    (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
    (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ)
    (hresp : (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x)
    (h3 : ∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
      α * (T : ℝ) < (t₂ : ℝ) - t₁ →
      (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
        ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
      min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i) :
    ∃ z : Fin d → L, (wcspInstance d L ι cl η M K ε).seqWelfare T x ≤
      ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) +
        Fintype.card ι * (1 + 4 * ε + ε * (1 + ε) + 2 * ε / (c * (1 - ε)) + α + 1 / (T : ℝ) +
          s + 3 * ε * (1 + s)) := by
  sorry

end AutobidInapprox
