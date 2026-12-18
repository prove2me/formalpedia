-- Prove2me | Theorems.hex_e3.hex_34.Thm_SFTvsICL_proposition_g_5
-- name    : SFTvsICL.proposition_g_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:04.647509+00:00
-- url     : https://prove2.me/theorems/e334428c-f5a9-5320-837c-022dbb7beaf3
-- title:
--   Proposition G.5 — unimodality of √((√A − √x)² + B(C − x)) − (√A − √x) on (0, C)
-- statement:
--   Fix $A,C>0$, $0<B<1$ with $A>C$, and let $g(x)=\sqrt{(\sqrt A-\sqrt x)^2+B(C-x)}-(\sqrt A-\sqrt x)$ on $(0,C)$. Let $x^*=\big((\sqrt A-\sqrt{A-(1-B)C})/(1-B)\big)^2$. Then:
--   * $x^*\in(0,C)$;
--   * $g$ is strictly increasing on $(0,x^*)$ and strictly decreasing on $(x^*,C)$, and $x^*$ is the unique maximizer of $g$ on $(0,C)$;
--   * $g'>0$ on $(0,x^*)$, $g'(x^*)=0$ and $g'<0$ on $(x^*,C)$;
--   * $g(x^*)=B\sqrt{x^*}=B(\sqrt A-\sqrt{A-(1-B)C})/(1-B)$.
--
--   Differences from the source:
--   - encoding: g'(x) > 0, g'(x*) = 0, g'(x) < 0 → HasDerivAt statements with the stated signs; reason: asserts the derivatives exist (no junk deriv value)
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition G.5, p. 78

import Mathlib

namespace SFTvsICL

open Set

/-- **Proposition G.5** (arXiv:2607.14371v1, pp. 78–80). Fix `A, C > 0`, `0 < B < 1`, `A > C`, and
`g(x) = √((√A − √x)² + B(C − x)) − (√A − √x)` on `(0, C)`. With
`x* = ((√A − √(A − (1 − B)C))/(1 − B))²`: `x* ∈ (0, C)`; `g` is strictly increasing on `(0, x*)`
and strictly decreasing on `(x*, C)`; `x*` is the unique maximizer of `g` on `(0, C)`;
`g' > 0` on `(0, x*)`, `g'(x*) = 0`, `g' < 0` on `(x*, C)`; and
`g(x*) = B√x* = B(√A − √(A − (1 − B)C))/(1 − B)`. -/
theorem proposition_g_5 (A B C : ℝ) (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) (hB1 : B < 1)
    (hAC : C < A) :
    let g : ℝ → ℝ := fun x =>
      Real.sqrt ((Real.sqrt A - Real.sqrt x) ^ 2 + B * (C - x)) - (Real.sqrt A - Real.sqrt x)
    let xs : ℝ := ((Real.sqrt A - Real.sqrt (A - (1 - B) * C)) / (1 - B)) ^ 2
    xs ∈ Ioo 0 C ∧ StrictMonoOn g (Ioo 0 xs) ∧ StrictAntiOn g (Ioo xs C) ∧
      (∀ x ∈ Ioo 0 C, x ≠ xs → g x < g xs) ∧
      (∀ x ∈ Ioo 0 xs, ∃ g' : ℝ, HasDerivAt g g' x ∧ 0 < g') ∧ HasDerivAt g 0 xs ∧
      (∀ x ∈ Ioo xs C, ∃ g' : ℝ, HasDerivAt g g' x ∧ g' < 0) ∧
      g xs = B * Real.sqrt xs ∧
      B * Real.sqrt xs = B * (Real.sqrt A - Real.sqrt (A - (1 - B) * C)) / (1 - B) := by sorry

end SFTvsICL
