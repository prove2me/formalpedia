-- Prove2me | Theorems.hex_dc.hex_ff.Thm_Gronwall_willett_sqrt
-- name    : Gronwall.willett_sqrt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:39:56.200824+00:00
-- url     : https://prove2.me/theorems/dcff57da-f577-53e7-b3ea-9082c287cfc5
-- title:
--   Square-root Gronwall inequality (Willett–Wong)
-- statement:
--   Let $t\le\tau$, $a\ge0$, $b\ge0$, and let $u:[t,\tau]\to[0,\infty)$ be a function such that $\sqrt u$ is integrable on $[t,\tau]$ and
--
--   $$u(s)\le a+b\int_t^s\sqrt{u(r)}\,dr\qquad\text{for all }s\in[t,\tau].$$
--
--   Then
--
--   $$u(s)\le\Big(\sqrt a+\frac b2\,(s-t)\Big)^2\qquad\text{for all }s\in[t,\tau].$$
--
--   This is the nonlinear (Bihari-type) generalization of Gronwall's inequality with the square-root nonlinearity, the case used in the proof of Lemma D.1 (Appendix D) of Guan–Liang–Xia. There it turns an integral inequality for $s\mapsto\mathbf E|X^{z,\pi}_s|^p$, whose right-hand side involves $(\mathbf E|X_u|^p)^{1/2}$, into an explicit bound. The bound is sharp: $u(s)=(\sqrt a+\frac b2(s-t))^2$ satisfies the hypothesis with equality.
--
--   **Formalization Note** The integral is the interval integral `∫ r in t..s`, and integrability of $\sqrt u$ on $[t,\tau]$ is assumed (in the application $u$ is a bounded measurable moment function).
-- source:
--   D. Willett and J.S.W. Wong, On the discrete analogues of some generalizations of Gronwall's inequality, Monatsh. Math. 69 (1965) 362-367, Theorem 2 (exponent p = 1/2); used in Guan, Liang, Xia, arXiv:2302.08181v1, Appendix D, proof of Lemma D.1

import Mathlib

open MeasureTheory Set

namespace Gronwall

/-- Square-root Gronwall inequality (Willett–Wong 1965, Theorem 2, case `p = 1/2`), as used in the
proof of Lemma D.1 of Guan–Liang–Xia: if `0 ≤ u(s) ≤ a + b ∫_t^s √u(r) dr` on `[t, τ]` with
`a, b ≥ 0`, then `u(s) ≤ (√a + (b/2)(s - t))²` on `[t, τ]`. -/
theorem willett_sqrt {u : ℝ → ℝ} {a b t τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu0 : ∀ s ∈ Icc t τ, 0 ≤ u s)
    (hint : IntegrableOn (fun r => Real.sqrt (u r)) (Icc t τ))
    (h : ∀ s ∈ Icc t τ, u s ≤ a + b * ∫ r in t..s, Real.sqrt (u r)) :
    ∀ s ∈ Icc t τ, u s ≤ (Real.sqrt a + b / 2 * (s - t)) ^ 2 := by sorry

end Gronwall
