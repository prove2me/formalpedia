-- Prove2me | Theorems.hex_e2.hex_24.Thm_MathlibGap_hasSum_cauchy_qBinomial
-- name    : MathlibGap.hasSum_cauchy_qBinomial
-- status  : Proved
-- author  : @domodus
-- created : 2026-12-06T02:57:23.527291+00:00
-- url     : https://prove2.me/theorems/e22411a5-e6b1-5f0c-8399-3878a3e87cd4
-- title:
--   Cauchy's $q$-binomial theorem: $\sum_n \frac{(a;q)_n}{(q;q)_n} z^n = \frac{(az;q)_\infty}{(z;q)_\infty}$
-- statement:
--   This is Cauchy's $q$-binomial theorem in its infinite form.
--
--   Let $a, q, z \in \mathbb{C}$ with $|q| < 1$ and $|z| < 1$. Write $(x;q)_n = \prod_{k=0}^{n-1}(1 - x q^k)$ for the $q$-shifted factorial and $(x;q)_\infty = \prod_{k=0}^{\infty}(1 - x q^k)$ for its infinite version. Then the series below converges and
--
--   $$
--   \sum_{n=0}^{\infty} \frac{(a;q)_n}{(q;q)_n}\, z^n = \frac{(az;q)_\infty}{(z;q)_\infty}.
--   $$
--
--   It contains Euler's two product expansions ($a = 0$ and $a \to \infty$ after rescaling) and is the basic input for the $q$-Gauss sum, Heine's transformation and Ramanujan's ${}_1\psi_1$ summation.
--
--   **Formalization Note** The products are written out with `Finset.range` and `tprod`, so the statement uses only Mathlib names; $(q;q)_n$ appears as $\prod_{k<n}(1 - q^{k+1})$. Under the hypotheses the denominator $(z;q)_\infty$ is nonzero.
-- source:
--   G. E. Andrews, The Theory of Partitions (1976), Theorem 2.1; G. Gasper and M. Rahman, Basic Hypergeometric Series, 2nd ed. (2004), eq. (1.3.2)

import Mathlib

namespace MathlibGap

theorem hasSum_cauchy_qBinomial (a q z : ℂ) (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (∏ k ∈ Finset.range n, (1 - a * q ^ k)) /
        (∏ k ∈ Finset.range n, (1 - q ^ (k + 1))) * z ^ n)
      ((∏' k : ℕ, (1 - a * z * q ^ k)) / ∏' k : ℕ, (1 - z * q ^ k)) := by sorry

end MathlibGap
