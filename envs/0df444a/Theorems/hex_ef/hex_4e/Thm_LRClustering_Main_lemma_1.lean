-- Prove2me | Theorems.hex_ef.hex_4e.Thm_LRClustering_Main_lemma_1
-- name    : LRClustering.Main.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T03:25:23.526484+00:00
-- url     : https://prove2.me/theorems/ef4e9a78-11db-5106-a835-529027a8a83e
-- title:
--   Lemma 1 — Gaussian-damped Cauchy integral (50) (corrected: uniform on strips $|\mathrm{Re}\,z|\le R$ and half-planes $\mathrm{Im}\,z\ge\varepsilon$)
-- statement:
--   Let $E\in\mathbb R$ and $\alpha>0$. For every $z$ with $\operatorname{Im}z>0$,
--   $$\lim_{T\to\infty}\frac1{2\pi i}\int_{-T}^{T}\frac{e^{iEt}e^{-\alpha t^2}}{t-z}\,dt=\frac1{2\sqrt{\pi\alpha}}\int_0^\infty e^{iwz}e^{-(w-E)^2/(4\alpha)}\,dw.\qquad(50)$$
--   Moreover, the convergence is uniform in $z$ on every strip $\{z:\operatorname{Im}z>0,\ |\operatorname{Re}z|\le R\}$, $R>0$, and on every half-plane $\{z:\operatorname{Im}z\ge\varepsilon\}$, $\varepsilon>0$.
--
--   The paper claims uniformity on all of $\mathbb C_+=\{\operatorname{Im}z>0\}$, which fails near the endpoints $z\to\pm T$ of the truncation interval; see the correction below.
--
--   Differences from the source:
--   - correction: the convergence in (50) is uniform in $z\in\mathbb C_+$ → the convergence holds for every $z\in\mathbb C_+$, uniformly on $\{z:\operatorname{Im}z>0,\ |\operatorname{Re}z|\le R\}$ for every $R>0$ and uniformly on $\{z:\operatorname{Im}z\ge\varepsilon\}$ for every $\varepsilon>0$; reason: the printed clause is false: for each $T$ the error $-\frac1{2\pi i}\int_{|t|>T}\frac{e^{iEt-\alpha t^2}}{t-z}dt$ grows like $\frac{e^{-\alpha T^2}}{2\pi}\log\frac1{\operatorname{Im}z}$ as $z=T+iy$, $y\to0^+$, so its supremum over $\mathbb C_+$ is $+\infty$ for every $T$ (DISPROOF.md). The paper's own estimate (53) assumes $0<2|z|<T$, which gives exactly the uniformity on bounded real parts. The proof of Theorem 2 uses only the pointwise limit at $z=ib$
-- source:
--   Nachtergaele, Sims, Lieb-Robinson Bounds and the Exponential Clustering Theorem, arXiv:math-ph/0506030v3, Lemma 1, p. 9, Eq. (50)

import Mathlib
import Definitions.hex_80.hex_19.Def_LRClustering_Main_GaussCauchy

set_option autoImplicit false
open scoped Topology

namespace LRClustering.Main

/-- Lemma 1, arXiv:math-ph/0506030v3, p. 9, Eq. (50) (corrected uniformity clause). For `E ∈ ℝ`,
`α > 0`: (i) for every `z` with `Im z > 0` the truncated integral converges to the right-hand
side of (50) as `T → ∞`; (ii) the convergence is uniform on every strip
`{z : Im z > 0, |Re z| ≤ R}`; (iii) it is uniform on every half-plane `{z : Im z ≥ ε}`, `ε > 0`.
(The paper's "uniform in `z ∈ ℂ₊`" is false: see the item's description.) -/
theorem lemma_1 (E α : ℝ) (hα : 0 < α) :
    (∀ z : ℂ, 0 < z.im →
      Filter.Tendsto (fun T : ℝ => gaussCauchyTrunc E α T z) Filter.atTop
        (𝓝 (gaussCauchyLimit E α z))) ∧
    (∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun T : ℝ => fun z : ℂ => gaussCauchyTrunc E α T z)
        (gaussCauchyLimit E α) Filter.atTop {z : ℂ | 0 < z.im ∧ |z.re| ≤ R}) ∧
    (∀ ε : ℝ, 0 < ε →
      TendstoUniformlyOn (fun T : ℝ => fun z : ℂ => gaussCauchyTrunc E α T z)
        (gaussCauchyLimit E α) Filter.atTop {z : ℂ | ε ≤ z.im}) := by sorry

end LRClustering.Main
