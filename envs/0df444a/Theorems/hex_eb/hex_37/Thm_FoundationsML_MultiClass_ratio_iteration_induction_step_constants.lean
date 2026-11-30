-- Prove2me | Theorems.hex_eb.hex_37.Thm_FoundationsML_MultiClass_ratio_iteration_induction_step_constants
-- name    : FoundationsML.MultiClass.ratio_iteration_induction_step_constants
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:40:26.472691+00:00
-- url     : https://prove2.me/theorems/eb376516-30bc-566d-98df-06f8670fae91
-- title:
--   Induction-step constants: $c(\varepsilon+\sqrt{r_k\varepsilon})\le r_{k+1}/2$ and $r_{k+1}/2+c\sqrt{r_k\varepsilon}\le r_{k+1}$ for $C\ge4c$ (Koltchinskii–Panchenko, Lemma 1)
-- statement:
--   This theorem records the arithmetic that closes the induction step of Lemma 1 in Koltchinskii and Panchenko's proof of Theorem 6. It is the "proper choice of the constant $C$" in the recursion defining the variance levels.
--
--   Let $c\ge0$ be the constant produced by the probabilistic estimates of the induction, see (3.9) and (3.14). Let $C>1$ with $C\ge4c$, and let $0<\varepsilon\le C^{-4}$. Define
--   $$
--   r_0=1,\qquad r_{k+1}=\min\big\{C\sqrt{r_k\varepsilon},\,1\big\}\quad(k\ge0).
--   $$
--   Then for every $k\ge0$:
--
--   1. $\varepsilon\le r_k$;
--   2. the minimum is attained by the first term: $r_{k+1}=C\sqrt{r_k\varepsilon}$;
--   3. $c\big(\varepsilon+\sqrt{r_k\varepsilon}\big)\le\frac12r_{k+1}$;
--   4. $\frac12r_{k+1}+c\sqrt{r_k\varepsilon}\le r_{k+1}$.
--
--   Item 3 is the step from (3.9), $P\{f\le\delta_{N,\frac12}\}\le c(\varepsilon+\sqrt{r_N\varepsilon})$, to $P\{f\le\delta_{N,\frac12}\}\le r_{N+1}/2$, i.e. $f\in\mathcal F_{N+1}$. Item 4 is the step from (3.14), $\sup_{f\in\mathcal F_{N+1}}P_n\{f\le\delta_{N+1}\}\le r_{N+1}/2+c\sqrt{r_N\varepsilon}$, to the bound $r_{N+1}$. Together they prove both parts (i) and (ii) of the induction.
--
--   **Formalization Note** The constant $C\ge4c$ is one explicit admissible choice; the paper only asserts that a suitable $C$ exists.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 3, proof of Theorem 6 (Lemma 1), p. 15: (3.9) P{f <= delta_{N,1/2}} <= c(eps + sqrt(r_N eps)); 'with a proper choice of constant C > 0 ... we have ... <= (1/2) C sqrt(r_N eps) = r_{N+1}/2'; (3.14) sup Pn{f <= delta_{N+1}} <= r_{N+1}/2 + c sqrt(r_N eps) <= C sqrt(r_N eps) = r_{N+1}

import Mathlib

namespace FoundationsML.MultiClass

open Real
theorem ratio_iteration_induction_step_constants (C c ε : ℝ) (hC1 : 1 < C) (hc : 0 ≤ c) (hcC : 4 * c ≤ C) (hε0 : 0 < ε)
    (hεC : ε ≤ (C ^ 4)⁻¹) (r : ℕ → ℝ) (hr0 : r 0 = 1)
    (hr : ∀ k, r (k + 1) = min (C * Real.sqrt (r k * ε)) 1) :
    (∀ k, ε ≤ r k) ∧ (∀ k, r (k + 1) = C * Real.sqrt (r k * ε)) ∧
    (∀ k, c * (ε + Real.sqrt (r k * ε)) ≤ r (k + 1) / 2) ∧
    (∀ k, r (k + 1) / 2 + c * Real.sqrt (r k * ε) ≤ r (k + 1)) := by sorry

end FoundationsML.MultiClass
