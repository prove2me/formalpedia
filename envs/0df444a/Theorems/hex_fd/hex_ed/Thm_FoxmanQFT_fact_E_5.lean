-- Prove2me | Theorems.hex_fd.hex_ed.Thm_FoxmanQFT_fact_E_5
-- name    : FoxmanQFT.fact_E_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:54.067181+00:00
-- url     : https://prove2.me/theorems/fded8181-e956-53e8-a905-ec5da40a0121
-- title:
--   Fact E.5 — ratio perturbation bound (corrected: $\Delta b<b$)
-- statement:
--   Let $a,b>0$ and let $\delta a,\delta b$ be perturbations with $|\delta a|\le\Delta a$ and $|\delta b|\le\Delta b<b$. Then
--   $$\left|\frac{a+\delta a}{b+\delta b}-\frac ab\right|\le\left|\frac{a\Delta b+b\Delta a}{b(b-\Delta b)}\right| .\qquad\text{(E.9)}$$
--   It is used to compare the norm ratios of Lemma E.6 with the multiplicity ratios.
--
--   Differences from the source:
--   - correction: for all a, b > 0 (no condition on Δb) → Δb < b; reason: for Δb ≥ b the left side can be undefined or unbounded: a = b = 1, Δa = 0, Δb = 2, δb = −0.99 gives 99 on the left and 2 on the right; the proof bounds |b + δb| ≥ b − Δb > 0, which needs Δb < b
--   - reading: a ± Δa, b ± Δb → a + δa, b + δb with |δa| ≤ Δa, |δb| ≤ Δb; reason: the proof's reading (independent signs); it contains the four sign choices
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Fact E.5, p. 68

import Mathlib

namespace FoxmanQFT

/-- Fact E.5 (arXiv:2605.05337v2, p. 68, Eq. (E.9)), with the boundary condition `Δb < b` of its
proof: for `a, b > 0` and perturbations `|δa| ≤ Δa`, `|δb| ≤ Δb < b`,
`|(a + δa)/(b + δb) - a/b| ≤ |(a Δb + b Δa)/(b (b - Δb))|`. -/
theorem fact_E_5 (a b Δa Δb δa δb : ℝ) (ha : 0 < a) (hb : 0 < b) (hΔb : Δb < b)
    (hδa : |δa| ≤ Δa) (hδb : |δb| ≤ Δb) :
    |(a + δa) / (b + δb) - a / b| ≤ |(a * Δb + b * Δa) / (b * (b - Δb))| := by sorry

end FoxmanQFT
