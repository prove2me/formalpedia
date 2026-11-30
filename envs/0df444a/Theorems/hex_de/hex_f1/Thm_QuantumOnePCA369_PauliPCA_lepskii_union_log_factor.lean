-- Prove2me | Theorems.hex_de.hex_f1.Thm_QuantumOnePCA369_PauliPCA_lepskii_union_log_factor
-- name    : QuantumOnePCA369.PauliPCA.lepskii_union_log_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:32:47.361502+00:00
-- url     : https://prove2.me/theorems/def19cf8-d1d7-5895-9489-7b7393e8131b
-- title:
--   Lemma 3.2: $\log(4dI/\delta)\le2\log(Rd/\delta)$ for $I=\lceil\log_2R\rceil$, $R\ge8$
-- statement:
--   Let $R\ge8$ (playing the role of $\beta^2_{\max}/\beta^2_{\min}$), $d\ge1$ and $0<\delta\le1$, and let $I=\lceil\log_2R\rceil$ be the number of doubling levels in Algorithm 1. Then $I\ge1$ and
--
--   $$\log\frac{4dI}{\delta}\ \le\ 2\log\frac{Rd}{\delta}.$$
--
--   Algorithm 1 calibrates its clipping thresholds and its stopping rule with the union-bound factor $\log(4dI/\delta)$. Lemma 3.2 states its error bound with $\log(\beta^2_{\max}/\beta^2_{\min}\cdot d/\delta)$. This inequality converts one into the other with the explicit constant $2$, so the "$\lesssim$" in Lemma 3.2 absorbs only a factor $\sqrt2$ from this step.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 3.2 and Algorithm 1 (p. 7): Algorithm 1 sets "$I=\lceil\log_2(\beta^2_{\max}/\beta^2_{\min})\rceil$" and "$\mu_i=\sqrt{\frac{M\beta_i^2}{\log(4dI/\delta)}}$" with $\beta^2_{\max}\ge8\beta^2_{\min}$, while Lemma 3.2 concludes "$\|\hat X-\mathbb EX_j\|_\infty\lesssim\sqrt{\frac{\beta^2\log(\beta^2_{\max}/\beta^2_{\min}\cdot d/\delta)}{M}}$"; the proof's bound "$\le16\sqrt{\beta^2_{i^*}\log(4dI/\delta)/M}$ ... The claim follows."

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem lepskii_union_log_factor :
    ∀ (R d δ : ℝ), 8 ≤ R → 1 ≤ d → 0 < δ → δ ≤ 1 → 1 ≤ ⌈Real.logb 2 R⌉₊ ∧ Real.log (4 * d * ⌈Real.logb 2 R⌉₊ / δ) ≤ 2 * Real.log (R * d / δ) := by sorry

end QuantumOnePCA369.PauliPCA
