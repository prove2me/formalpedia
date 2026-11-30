-- Prove2me | Theorems.hex_ec.hex_50.Thm_HodgeComputer_FourPlusTwoResidual_cubic_chart_source_identities
-- name    : HodgeComputer.FourPlusTwoResidual.cubic_chart_source_identities
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-16T06:54:25.39177+00:00
-- url     : https://prove2.me/theorems/ec50e959-83b4-48d1-ab52-fdb87da3cb53
-- title:
--   Closed current divergence and w^(-5) source factorization on the four-plus-two cubic chart
-- statement:
--   Over a field $K$ of characteristic zero, let $P(t) = p_0 + p_1 t^2 + p_2 t^4 + p_3 t^6$ be a cubic polynomial in $t^2$ with moving root $\alpha$ satisfying $P(\alpha) = 0$, moving section $\beta \neq 0$, and directional tangents $(a_r, a_s, b_r, b_s)$ satisfying $b_r = \beta(P_{r,\alpha} + P_{t,\alpha} a_r)/(3 h_\alpha)$ and $b_s = \beta(P_{s,\alpha} + P_{t,\alpha} a_s)/(3 h_\alpha)$ with $h_\alpha \neq 0$.
--
--   For the closed moving-point current $(q_t, q_r, q_s)$ with pole $(t^2 - \alpha^2)^{-1}$, the chart divergence and source residue satisfy the exact triangular factorization, divergence identity, and pole-denominator cancellation:
--
--   $$-\Bigl(P\,\operatorname{div}q - \tfrac{2}{3}\,q(P)\Bigr) = \frac{4\beta^2\,N}{3\,(t^2 - \alpha^2)}.$$
-- source:
--   Hodge Computer discussion #120 (four-plus-two-current/algebra/verify_current_formulas.py); FourPlusTwoCubicChart.lean

import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem HodgeComputer.FourPlusTwoResidual.cubic_chart_source_identities
    {K : Type*} [Field K] [CharZero K]
    (p pr ps : Fin 4 → K)
    (t alpha beta U V ar as_ br bs hPa Pra Psa Pta : K)
    (hden : t ^ 2 - alpha ^ 2 ≠ 0)
    (hPa_ne : hPa ≠ 0)
    (hbeta : beta ≠ 0)
    (hbr : br = beta * (Pra + Pta * ar) / (3 * hPa))
    (hbs : bs = beta * (Psa + Pta * as_) / (3 * hPa))
    (hsum : p 0 + p 1 * alpha ^ 2 + p 2 * alpha ^ 4 + p 3 * alpha ^ 6 = 0) :
    let P (q : Fin 4 → K) (x : K) := q 0 + q 1 * x ^ 2 + q 2 * x ^ 4 + q 3 * x ^ 6
    let dPt := 2 * p 1 * t + 4 * p 2 * t ^ 3 + 6 * p 3 * t ^ 5
    let Z := U * as_ - V * ar
    let M := U * Psa - V * Pra
    let T := (Pta * Z + M) / hPa
    let dqt_t := -2 * beta ^ 2 * Z * ((t ^ 2 - alpha ^ 2) - 2 * t ^ 2) / (t ^ 2 - alpha ^ 2) ^ 2
    let dqr_a := 2 * beta ^ 2 * V * ((t ^ 2 - alpha ^ 2) + 2 * alpha ^ 2) / (t ^ 2 - alpha ^ 2) ^ 2
    let dqr_b := 4 * beta * alpha * V / (t ^ 2 - alpha ^ 2)
    let dqs_a := -2 * beta ^ 2 * U * ((t ^ 2 - alpha ^ 2) + 2 * alpha ^ 2) / (t ^ 2 - alpha ^ 2) ^ 2
    let dqs_b := -4 * beta * alpha * U / (t ^ 2 - alpha ^ 2)
    let divq := dqt_t + (dqr_a * ar + dqr_b * br) + (dqs_a * as_ + dqs_b * bs)
    let qt := -2 * beta ^ 2 * t * Z / (t ^ 2 - alpha ^ 2)
    let qr := 2 * beta ^ 2 * alpha * V / (t ^ 2 - alpha ^ 2)
    let qs := -2 * beta ^ 2 * alpha * U / (t ^ 2 - alpha ^ 2)
    let N := alpha * P p t * T - alpha * (U * P ps t - V * P pr t) - t * dPt * Z
    let gamma := (p 1 + alpha ^ 2 * p 2 + alpha ^ 4 * p 3) +
      (p 2 + alpha ^ 2 * p 3) * t ^ 2 + p 3 * t ^ 4
    (P p t = (t ^ 2 - alpha ^ 2) * gamma) ∧
    (divq = -4 * beta ^ 2 * alpha * T / (3 * (t ^ 2 - alpha ^ 2))) ∧
    (-(P p t * divq - (2 / 3 : K) * (qt * dPt + qr * P pr t + qs * P ps t)) =
      (4 / 3 : K) * beta ^ 2 * N / (t ^ 2 - alpha ^ 2)) := by sorry
