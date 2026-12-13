-- Prove2me | Theorems.hex_eb.hex_59.Thm_ThreePrimes_norm_sum_typeI_conv_le
-- name    : ThreePrimes.norm_sum_typeI_conv_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:30.688379+00:00
-- url     : https://prove2.me/theorems/eb59bca8-6a70-5951-aa2c-9285a1fb1495
-- title:
--   The type I term μ_{≤U} * Λ_{≤V} * 1
-- statement:
--   Here $e(x) = e^{2\pi i x}$, $\|x\|$ is the distance from $x$ to the nearest integer (`distInt`), and $\alpha$ is close to a reduced fraction: $(a, q) = 1$, $q \ge 2$ and $|\alpha - a/q| \le 1/q^2$. Here $f_{\le U}$ and $f_{>U}$ are $f$ restricted to $n \le U$ and to $n > U$ (`low`, `high`), $*$ is Dirichlet convolution and $\mathbf 1$ the constant function. If $N \ge 1$ and $UV \le N$, then with $T_I$ as in `TI`,
--   $$\Big|\sum_{1 \le n \le N} (\mu_{\le U} * \Lambda_{\le V} * \mathbf 1)(n)\, e(n\alpha)\Big| \le \log(N + 1)\,T_I(q, N, UV).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Vinogradov.lean#L198-L263

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.norm_sum_typeI_conv_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U V : ℕ} (hN : 1 ≤ N) (hUV : U * V ≤ N) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * low Λ V *
        (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)‖ ≤
      Real.log (N + 1) * TI q N (U * V) := by sorry
