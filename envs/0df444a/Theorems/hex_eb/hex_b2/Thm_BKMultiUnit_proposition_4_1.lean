-- Prove2me | Theorems.hex_eb.hex_b2.Thm_BKMultiUnit_proposition_4_1
-- name    : BKMultiUnit.proposition_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:27:40.307435+00:00
-- url     : https://prove2.me/theorems/ebb2a16b-a732-5420-a500-c79f23e239a9
-- title:
--   Proposition 4.1 — CC over λ-regular distributions equals CC over truncated λ-generalized Pareto distributions (corrected: atom-tolerant class)
-- statement:
--   **Proposition 4.1 (Characterization of a subclass of worst-case $\lambda$-regular distributions).** For any $\lambda\in[0,1]$, $m,n\in\mathbb N$ with $m\le n$, and $\Gamma\in(0,1]$, the competition complexity of the VCG Auction in the $m$-unit, $n$-buyer market over the $\lambda$-regular distributions equals that over the truncated $\lambda$-generalized Pareto distributions:
--   $$\mathrm{CC}(m,n,\mathcal F_{(\lambda\text{-Reg})},\Gamma)=\mathrm{CC}(m,n,\mathcal F^*_{(\lambda)},\Gamma),$$
--   as an equality in $\mathbb N\cup\{\infty\}$. Here $\mathcal F^*_{(0)}=\mathcal F_{TEXP}$ and $\mathcal F^*_{(1)}=\{F_{(1,r)}:r\ge1\}$.
--
--   Differences from the source:
--   - correction: λ-regular / MHR distributions are defined for distributions with a density f (PDF p. 8: "We assume that F has a probability density function"), via λ·v − (1−F(v))/f(v) non-decreasing (p. 9) → lambdaRegClass λ: probability measures on [0,∞) with v ↦ S(v)^{−λ} (resp. −log S(v) at λ = 0) convex on {v ≥ 0 : S(v) > 0}, S(v) = Pr[x ≥ v] (published SinglePointPricing.Det.IsAlphaSR (1−λ)), plus a monopoly price in the support; no density required, so an atom at the top of the support is allowed; reason: the paper's own worst-case distributions F_(0,r), F_(λ,r) (Definitions 3.1, 4.1) have an atom of mass 1/r at r and are asserted to lie in F_MHR / F_(λ-Reg) (PDF pp. 12, 15); with the density requirement F_TEXP ⊄ F_MHR and the worst-case reduction compares against a class that does not contain its own extremal distributions. For distributions with a density the two conditions coincide ((S^{−λ})'' = λS^{−λ}(h' + λh²), h = f/S); the class only adds distributions with a top atom. Excluded cases: none of the paper's distributions
--   - reading: m, n ∈ ℕ with m ≤ n → any natural numbers m ≤ n, including m = 0 (both sides 0); reason: the paper does not say whether ℕ contains 0; the m = 0 instance is degenerate and true
--   - encoding: RevOPT_{m:n}(F): revenue of the Bayesian-Optimal Mechanism with a (unspecified) monopoly reserve r* (Lemma 2.1) → revOPT m n μ = supremum over all monopoly reserves r of the mechanism's revenue revOPTWith m n μ r; reason: for the paper's distributions every monopoly reserve gives the same optimal revenue, so the supremum is that common value
--   - encoding: CC = min{k ∈ ℕ : …}, ∞ if no k works; revenues are expectations → compComplexity / ccSL in ℕ∞ (infimum over k ∈ ℕ, ⊤ when empty); revenues are ℝ≥0∞ lower integrals over the product law μ^N, Γ enters as ENNReal.ofReal Γ; reason: Lean convention for the paper's min-or-∞ and for non-negative expectations; same instances
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Proposition 4.1, p. 15

import Mathlib
import Definitions.hex_ba.hex_65.Def_BKMultiUnit_compComplexity
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass
import Definitions.hex_68.hex_b0.Def_BKMultiUnit_worstClass

open MeasureTheory

namespace BKMultiUnit

/-- **Proposition 4.1** (Characterization of a subclass of worst-case λ-regular distributions;
Babaioff, Feng and Luo, arXiv:2602.11959v1, Proposition 4.1, p. 15 (PDF p. 15)). For any
`λ ∈ [0, 1]`, `m, n ∈ ℕ` with `m ≤ n`, and `Γ ∈ (0, 1]`,
`CC(m, n, F_(λ-Reg), Γ) = CC(m, n, F*_(λ), Γ)`.

Formalization Note. An equality in `ℕ∞` (both sides may be `∞`). `F_(λ-Reg) = lambdaRegClass λ`
(atom-tolerant, with the monopoly-price assumption) and `F*_(λ) = worstClass λ` (`F_TEXP` at
`λ = 0`; `r ≥ 1` unbounded at `λ = 1`). No lower bound on `m` is imposed (at `m = 0` both sides
are `0`). -/
theorem proposition_4_1 (lam : ℝ) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (m n : ℕ) (hmn : m ≤ n)
    (Γ : ℝ) (hΓ : Γ ∈ Set.Ioc (0 : ℝ) 1) :
    compComplexity m n (lambdaRegClass lam) Γ = compComplexity m n (worstClass lam) Γ := by sorry

end BKMultiUnit
