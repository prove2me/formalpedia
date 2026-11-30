-- Prove2me | Theorems.hex_dc.hex_39.Thm_NullConeReplica_cap_bound_of_saddle_ratio
-- name    : NullConeReplica.cap_bound_of_saddle_ratio
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:19:48.000267+00:00
-- url     : https://prove2.me/theorems/dc3969fa-ff86-4c7d-a00f-cf5026e6f6bc
-- title:
--   Exact cap-mass bound from an additive saddle-purity loss
-- statement:
--   Let $Z>0$ and $T\leq Z$ be exact moments, and let $M>0$ be the saddle volume. Suppose the regular ratio $R$ is at least $1/M$. If $\theta<1$ and the exact purity satisfies $T/Z^2\geq R-\theta/M$, then
--
--   $$
--   Z\leq \frac{M}{1-\theta}.
--   $$
--
--   This is the finite-cut mass bound under an additive loss from the regular saddle ratio.
-- source:
--   Original Prove2Me replica comparison motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (D.49), https://arxiv.org/html/2611.34924v1#A4.E49.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem NullConeReplica.cap_bound_of_saddle_ratio {Z T M θ R : ℝ} (hZ : 0 < Z) (hi : T ≤ Z)
    (hM : 0 < M) (loss : θ < 1) (regular : 1/M ≤ R)
    (comparison : R - θ/M ≤ T / Z^2) : Z ≤ M/(1-θ) := by sorry
