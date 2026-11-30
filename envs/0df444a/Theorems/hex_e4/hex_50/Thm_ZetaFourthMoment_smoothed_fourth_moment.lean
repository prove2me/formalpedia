-- Prove2me | Theorems.hex_e4.hex_50.Thm_ZetaFourthMoment_smoothed_fourth_moment
-- name    : ZetaFourthMoment.smoothed_fourth_moment
-- status  : Open
-- author  : @domodus
-- created : 2026-11-27T16:50:56.303456+00:00
-- url     : https://prove2.me/theorems/e450fa1c-3e81-4623-b8fb-b40e93285cb9
-- title:
--   Smoothed fourth moment: $\int|\zeta(\tfrac12+it)|^4w(t)\,dt=\int Q(\log t)\,w(t)\,dt+O(\beta/\log^B\beta)$
-- statement:
--   Let $S$ be Mathlib's smooth transition function (`Real.smoothTransition`): smooth, nondecreasing, $S(x)=0$ for $x\le0$ and $S(x)=1$ for $x\ge1$. For $\alpha<\beta$ and $\Delta>0$ put
--
--   $$w_{\alpha,\beta,\Delta}(t)=S\Bigl(\frac{t-\alpha}{\Delta}\Bigr)\,S\Bigl(\frac{\beta-t}{\Delta}\Bigr),$$
--
--   a smooth plateau that vanishes outside $[\alpha,\beta]$ and equals $1$ on $[\alpha+\Delta,\beta-\Delta]$. There is a real polynomial $Q$ of degree at most $4$ with the following property. For all $A,B>0$ there are constants $C$ and $T_0$ such that, whenever $T_0\le\alpha$, $\alpha+2\Delta\le\beta$ and $\Delta\ge\beta/(\log\beta)^A$,
--
--   $$\left|\int_\alpha^\beta\bigl|\zeta(\tfrac12+it)\bigr|^4w_{\alpha,\beta,\Delta}(t)\,dt-\int_\alpha^\beta Q(\log t)\,w_{\alpha,\beta,\Delta}(t)\,dt\right|\le\frac{C\beta}{(\log\beta)^B}.$$
--
--   So $|\zeta(\tfrac12+it)|^4$ has mean density $Q(\log t)$ against smooth weights whose transitions are longer than $\beta/(\log\beta)^A$. It follows from Heath-Brown's asymptotic $\int_0^T|\zeta(\tfrac12+it)|^4dt=TP(\log T)+O(T^{7/8+\varepsilon})$ by integrating by parts against $w$, which has total variation $2$; here $Q(x)=P(x)+P'(x)$. It is the analytic core of the fourth moment asymptotic: removing the smoothing is a sandwich argument (`LindelofHypothesis.fourth_moment_asymptotic`).
-- source:
--   D. R. Heath-Brown, The fourth power moment of the Riemann zeta function, Proc. London Math. Soc. (3) 38 (1979), 385–422, Theorem 1; this is the smoothed consequence used to formalize it.

import Mathlib

namespace ZetaFourthMoment

theorem smoothed_fourth_moment :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ 4 ∧ ∀ A B : ℝ, 0 < A → 0 < B → ∃ C T₀ : ℝ,
      ∀ α β Δ : ℝ, T₀ ≤ α → α + 2 * Δ ≤ β → β / Real.log β ^ A ≤ Δ →
        |(∫ t in α..β, ‖riemannZeta (1 / 2 + t * Complex.I)‖ ^ 4 *
              (Real.smoothTransition ((t - α) / Δ) * Real.smoothTransition ((β - t) / Δ))) -
          ∫ t in α..β, Q.eval (Real.log t) *
              (Real.smoothTransition ((t - α) / Δ) * Real.smoothTransition ((β - t) / Δ))|
          ≤ C * β / Real.log β ^ B := by sorry

end ZetaFourthMoment
