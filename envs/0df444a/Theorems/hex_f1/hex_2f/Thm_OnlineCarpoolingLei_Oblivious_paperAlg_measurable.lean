-- Prove2me | Theorems.hex_f1.hex_2f.Thm_OnlineCarpoolingLei_Oblivious_paperAlg_measurable
-- name    : OnlineCarpoolingLei.Oblivious.paperAlg_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:42:33.309459+00:00
-- url     : https://prove2.me/theorems/f12f6df0-0732-5b8e-9aea-864ab79a71fc
-- title:
--   The carpooling rule of §3.2 is measurable in its tape
-- statement:
--   Fix $n$ and consider the randomized online orientation rule of §3.2: at step $t+1$ it recomputes the laws $\mu_t$ and the admissible selection $p_{t+1}$ from the revealed edges $e_1,\dots,e_{t+1}$, recomputes the current discrepancy vector $d_t$ from the earlier tape values $U_1,\dots,U_t$, and outputs the sign
--
--   $$\varepsilon_{t+1}=\begin{cases}+1, & U_{t+1}<p_{t+1}(d_t),\\ -1, & \text{otherwise.}\end{cases}$$
--
--   For every $t$ and every fixed edge prefix $e_1,\dots,e_{t+1}$, the map $(U_1,\dots,U_{t+1})\in\mathbb R^{t+1}\mapsto \varepsilon_{t+1}\in\{\pm1\}$ is Borel measurable.
--
--   This is the measurability requirement placed on randomized online algorithms in the statement of Theorem 1.2.
--
--   **Formalization Note** The rule is `paperAlg n`, and measurability is `OnlineAlgorithm.IsMeasurable`: measurability of the Boolean output in the tape prefix `Fin (t+1) → ℝ`.
-- source:
--   Yuhao Lei, Online carpooling against an oblivious adversary, STOC 2027 submission #416, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/416.pdf, §3.2 (p.6), rule (3.3)

import Mathlib
import Definitions.hex_c6.hex_af.Def_OnlineCarpoolingLei_Oblivious_Algorithm

namespace OnlineCarpoolingLei.Oblivious

/-- The online rule of §3.2 is measurable in the tape values for every fixed edge prefix. -/
theorem paperAlg_measurable (n : ℕ) : (paperAlg n).IsMeasurable := by sorry

end OnlineCarpoolingLei.Oblivious
