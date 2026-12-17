-- Prove2me | Theorems.hex_e0.hex_6f.Thm_BKMultiUnit_theorem_3_2
-- name    : BKMultiUnit.theorem_3_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:29:03.981127+00:00
-- url     : https://prove2.me/theorems/e06f4283-96f9-5f0b-a81d-f12341d57d34
-- title:
--   Theorem 3.2 — (e^{1/e}−1)·n ≤ CC(n, F_MHR) ≤ ⌈(e^{1/e}−1)·n + 1.05 ln n⌉ for every n (corrected: atom-tolerant MHR class)
-- statement:
--   **Theorem 3.2 (Balanced market with MHR distributions).** For every $n\ge1$, the competition complexity of the VCG Auction for an $n$-unit, $n$-buyer market over the class of MHR distributions satisfies
--   $$\left(e^{1/e}-1\right)\cdot n\ \le\ \mathrm{CC}(n,\mathcal F_{MHR})\ \le\ \left\lceil\left(e^{1/e}-1\right)\cdot n+1.05\ln n\right\rceil .$$
--   Here $\mathrm{CC}(n,\mathcal F_{MHR})=\mathrm{CC}(n,n,\mathcal F_{MHR},1)$ is the least number $k\ge0$ of additional buyers such that $\mathrm{RevVCG}_{n:n+k}(F)\ge\mathrm{RevOPT}_{n:n}(F)$ for every MHR distribution $F$ ($\infty$ if there is none). Both inequalities are asserted for every $n\ge1$; the upper bound in particular makes $\mathrm{CC}$ finite.
--
--   Differences from the source:
--   - correction: λ-regular / MHR distributions are defined for distributions with a density f (PDF p. 8: "We assume that F has a probability density function"), via λ·v − (1−F(v))/f(v) non-decreasing (p. 9) → lambdaRegClass λ: probability measures on [0,∞) with v ↦ S(v)^{−λ} (resp. −log S(v) at λ = 0) convex on {v ≥ 0 : S(v) > 0}, S(v) = Pr[x ≥ v] (published SinglePointPricing.Det.IsAlphaSR (1−λ)), plus a monopoly price in the support; no density required, so an atom at the top of the support is allowed; reason: the paper's own worst-case distributions F_(0,r), F_(λ,r) (Definitions 3.1, 4.1) have an atom of mass 1/r at r and are asserted to lie in F_MHR / F_(λ-Reg) (PDF pp. 12, 15); with the density requirement F_TEXP ⊄ F_MHR and the worst-case reduction compares against a class that does not contain its own extremal distributions. For distributions with a density the two conditions coincide ((S^{−λ})'' = λS^{−λ}(h' + λh²), h = f/S); the class only adds distributions with a top atom. Excluded cases: none of the paper's distributions
--   - reading: "For any n ∈ ℕ" → every n ≥ 1; reason: the bound contains ln n, undefined at n = 0, and the paper's proof and Table 1 start at n = 1
--   - encoding: the real inequality (e^{1/e} − 1)·n ≤ CC(n, F_MHR) and CC ≤ ⌈…⌉ → ENNReal.ofReal((e^{1/e} − 1)·n) ≤ (CC : ℝ≥0∞) and CC ≤ (Nat.ceil(…) : ℕ∞); reason: CC lies in ℕ∞; comparing in ℝ≥0∞ keeps CC = ∞ meaningful (it would violate the bound) rather than mapping it to a junk real; same instances
--   - encoding: RevOPT_{m:n}(F): revenue of the Bayesian-Optimal Mechanism with a (unspecified) monopoly reserve r* (Lemma 2.1) → revOPT m n μ = supremum over all monopoly reserves r of the mechanism's revenue revOPTWith m n μ r; reason: for the paper's distributions every monopoly reserve gives the same optimal revenue, so the supremum is that common value
--   - encoding: CC(n, 𝓕) = min{k ∈ ℕ : ∀F ∈ 𝓕, RevVCG_{n:n+k}(F) ≥ RevOPT_{n:n}(F)}, ∞ if no k works; revenues are expectations → compComplexity n n 𝓕 1 in ℕ∞ (infimum over k ∈ ℕ, ⊤ when empty); revenues are ℝ≥0∞ lower integrals over the product law μ^N, Γ = 1 enters as ENNReal.ofReal 1; reason: Lean convention for the paper's min-or-∞ and for non-negative expectations; same instances
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Theorem 3.2, p. 13

import Mathlib
import Definitions.hex_ba.hex_65.Def_BKMultiUnit_compComplexity
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass

open MeasureTheory
open scoped ENNReal

namespace BKMultiUnit

/-- **Theorem 3.2** (Balanced market with MHR distributions; Babaioff, Feng and Luo,
arXiv:2602.11959v1, Theorem 3.2, p. 13 (PDF p. 13)). For any `n ∈ ℕ`, the competition complexity of
the VCG Auction for an `n`-unit `n`-buyer market over the class of MHR distributions satisfies
`(e^{1/e} − 1) · n ≤ CC(n, F_MHR) ≤ ⌈(e^{1/e} − 1) · n + 1.05 ln n⌉`.

Formalization Note. `F_MHR = lambdaRegClass 0` (λ = 0; atom-tolerant, with the standing
monopoly-price assumption) and `CC(n, 𝓕) = compComplexity n n 𝓕 1`, a value in `ℕ∞`. The lower bound
compares the real number `(e^{1/e} − 1) n` with `CC` in `ℝ≥0∞` (`CC = ∞` is allowed by the
statement but excluded by the upper bound); the upper bound is in `ℕ∞` with `Nat.ceil`. `n ∈ ℕ` is
read as `n ≥ 1` (the statement involves `ln n`). Both inequalities are asserted for every `n ≥ 1`. -/
theorem theorem_3_2 (n : ℕ) (hn : 1 ≤ n) :
    ENNReal.ofReal ((Real.exp (1 / Real.exp 1) - 1) * n) ≤
        ((compComplexity n n (lambdaRegClass 0) 1 : ℕ∞) : ℝ≥0∞) ∧
      compComplexity n n (lambdaRegClass 0) 1 ≤
        ((⌈(Real.exp (1 / Real.exp 1) - 1) * n + 1.05 * Real.log n⌉₊ : ℕ) : ℕ∞) := by sorry

end BKMultiUnit
