-- Prove2me | Theorems.hex_eb.hex_b7.Thm_FoundationsML_ModelSelection_binary_kl_ge_sq_div_two_mul_lower
-- name    : FoundationsML.ModelSelection.binary_kl_ge_sq_div_two_mul_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:38:52.630509+00:00
-- url     : https://prove2.me/theorems/ebb72676-13a1-5a1e-a825-052b237f2323
-- title:
--   Binary relative entropy below the mean: $\mathrm{kl}(q\|p)\ge(p-q)^2/(2p)$ for $0<q\le p<1$
-- statement:
--   A quadratic lower bound on the binary relative entropy, with variance-sensitive constant, for deviations below the mean.
--
--   For real numbers $q,p$ with $0<q\le p<1$, let
--   $$\mathrm{kl}(q\,\|\,p)=q\log\frac qp+(1-q)\log\frac{1-q}{1-p}$$
--   be the relative entropy between the Bernoulli distributions with parameters $q$ and $p$. Then
--   $$\mathrm{kl}(q\,\|\,p)\ \ge\ \frac{(p-q)^2}{2p}.$$
--
--   Combined with the relative-entropy Chernoff bound `holdout_error_kl_chernoff_lower`, $\mathbb P[\widehat R_S\le q]\le e^{-m\,\mathrm{kl}(q\|R)}$, this gives the multiplicative lower tail $\mathbb P[\widehat R_S\le(1-\gamma)R]\le e^{-mR\gamma^2/2}$ (take $q=(1-\gamma)R$). Unlike Pinsker's inequality $\mathrm{kl}(q\|p)\ge2(p-q)^2$, the constant $1/(2p)$ improves as $p\to0$. This is what produces the fast rates for hypotheses with small error.
-- source:
--   M. Mitzenmacher, E. Upfal, Probability and Computing, Cambridge Univ. Press 2005, Theorem 4.5 and its proof (lower-tail multiplicative Chernoff exponent); Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Appendix D (Chernoff bounds) and Section 4.4

import Mathlib

namespace FoundationsML.ModelSelection

/-- Lower bound on the binary relative entropy below the mean: for `0 < q ≤ p < 1`,
`kl(q ‖ p) ≥ (p − q)² / (2p)` (Mitzenmacher & Upfal, *Probability and Computing*, 2005, proof of
Theorem 4.5; links the relative-entropy Chernoff bound to the multiplicative Chernoff bound used
for hold-out errors, Mohri, Rostamizadeh & Talwalkar 2018, Appendix D / Section 4.4). -/
theorem binary_kl_ge_sq_div_two_mul_lower (p q : ℝ) (hq : 0 < q) (hqp : q ≤ p) (hp1 : p < 1) :
    (p - q) ^ 2 / (2 * p) ≤
      q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by sorry

end FoundationsML.ModelSelection
