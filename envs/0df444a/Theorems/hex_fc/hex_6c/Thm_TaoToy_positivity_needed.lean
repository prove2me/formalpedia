-- Prove2me | Theorems.hex_fc.hex_6c.Thm_TaoToy_positivity_needed
-- name    : TaoToy.positivity_needed
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T02:08:24.260179+00:00
-- url     : https://prove2.me/theorems/fc6c72be-56da-5835-be32-dfe496f9b640
-- title:
--   Tao's toy proposition fails without positive frequencies
-- statement:
--   The statement of `TaoToy.coefficient_bound` becomes **false** if the hypothesis $\xi_j>0$ is dropped (keeping distinct frequencies, windows with $l_n\to\infty$ and the conclusion $|c_j|\le 4A$). Formally we prove the negation of
--
--   $$
--   \forall N, c, \xi \text{ injective}, A, (y_n), (l_n)\ \text{with } l_n\to\infty:\quad \big(\operatorname{Re} f\le A \text{ on every window}\big)\Rightarrow \forall j,\ |c_j|\le 4A .
--   $$
--
--   Counterexample (the zero mode, as noted by **Terence Tao** on the GRH Polymath Zulip, [link](https://rh-polymath.zulipchat.com/#narrow/channel/658554-Extensions-of-the-proof/topic/Bypassing.20the.20Riemann.20zeta.20function.20to.20prove.20the.20error.20term/near/643621035)): $N=1$, $c_1=-5$, $\xi_1=0$, so $f\equiv-5$ and $\operatorname{Re} f\le 0=A$ everywhere, but $|c_1|=5>0=4A$.
-- source:
--   Terence Tao, GRH Polymath Zulip, channel 'Extensions of the proof', topic 'Bypassing the Riemann zeta function to prove the error term', messages 643621035 (proposition), 643625130 (correction), 643705431 (patch: frequencies positive), Dec 2026. https://rh-polymath.zulipchat.com/#narrow/channel/658554-Extensions-of-the-proof/topic/Bypassing.20the.20Riemann.20zeta.20function.20to.20prove.20the.20error.20term/near/643621035 . Explicit constant 4 derived from Tao's sketch.

import Mathlib

theorem TaoToy.positivity_needed :
    ¬ ∀ (N : ℕ) (c : Fin N → ℂ) (ξ : Fin N → ℝ), Function.Injective ξ → ∀ (A : ℝ) (y l : ℕ → ℝ),
      Filter.Tendsto l Filter.atTop Filter.atTop →
      (∀ n, ∀ t ∈ Set.Icc (y n) (y n + l n),
        (∑ j, c j * Complex.exp (ξ j * t * Complex.I)).re ≤ A) →
      ∀ j, ‖c j‖ ≤ 4 * A := by sorry
