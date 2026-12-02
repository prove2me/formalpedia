-- Prove2me | Theorems.hex_fa.hex_9a.Thm_InfoRelaxTS_Gap_remark_8_supersolution
-- name    : InfoRelaxTS.Gap.remark_8_supersolution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:13:47.664585+00:00
-- url     : https://prove2.me/theorems/fa9a0b29-f994-5c20-ba02-566999da9f9b
-- title:
--   Remark 8 (167): supersolution inequality along trajectories
-- statement:
--   This is Remark 8 (167) of Min, Maglaras and Moallemi.
--
--   Let $\hat V$ be a supersolution in the sense of (166). Fix the horizon $T$, the prior belief $y$, an outcome $\omega$, a time $t\in\{1,\dots,T\}$, a prefix of actions $a_{1:t-1}$, and an arm $a$. Write $y_{t-1}=y_{t-1}(a_{1:t-1},\omega;y)$ for the belief after the first $t-1$ actions. Then
--
--   $$
--   \hat V(T-t+1,\,y_{t-1})\ \ge\ \mathbb E_y\bigl[r_t(a_{1:t-1}\oplus a,\omega)+\hat V(T-t,\,y_t(a_{1:t-1}\oplus a,\omega;y))\,\big|\,\mathcal H_{t-1}(a_{1:t-1},\omega)\bigr].
--   $$
--
--   Given $\mathcal H_{t-1}$, the next reward of arm $a$ has the predictive law at the belief $y_{t-1}$ (Remark 9). The conditional expectation is therefore $\mathbb E_{y_{t-1,a}}[R]+\mathbb E_{y_{t-1,a}}[\hat V(T-t,\mathcal U(y_{t-1},R,a))]$, and the inequality is the supersolution condition evaluated at the belief $y_{t-1}$. This is the step used in the backward induction proving Lemma 2.
--
--   **Formalization Note** Time is 0-based in Lean: the prefix consists of the first `t` entries of `s`, and the remaining horizons $T-t+1$ and $T-t$ become `T - t` and `T - t - 1`.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Appendix C.3, pp. 60-61, Remark 8, eq. (167)

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting
import Definitions.hex_db.hex_d4.Def_InfoRelaxTS_Gap_Desai

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem remark_8_supersolution {K : ℕ} (M : NEFModel K) (Vh : ℕ → (Fin K → ℝ × ℝ) → ℝ)
    (hV : IsSupersolution M Vh) (T : ℕ) (y : Fin K → ℝ × ℝ) (ω : Outcome K)
    (s : Fin T → Fin K) (t : ℕ) (ht : t < T) (a : Fin K) :
    (∫ r, r ∂predLaw M a (postBelief y ω (pullsUpTo s t) a)) +
        (∫ r, Vh (T - t - 1) (Function.update (postBelief y ω (pullsUpTo s t)) a
          (U (postBelief y ω (pullsUpTo s t) a) r)) ∂predLaw M a (postBelief y ω (pullsUpTo s t) a))
      ≤ Vh (T - t) (postBelief y ω (pullsUpTo s t)) := by sorry

end InfoRelaxTS.Gap
