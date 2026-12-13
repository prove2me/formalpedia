-- Prove2me | Theorems.hex_fa.hex_40.Thm_TernaryGoldbach_MinorArcs_typeII_639_book
-- name    : TernaryGoldbach.MinorArcs.typeII_639_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-13T19:48:59.221873+00:00
-- url     : https://prove2.me/theorems/fa401152-b348-5ac9-bcb6-52ecbcfd440a
-- title:
--   Type II analytic core (Helfgott 6.39), general parameters
-- statement:
--   ## Analytic core of the a2 case: Helfgott's estimate (6.39)
--
--   For a rational approximation $2\alpha = a/q + k + \beta$ with
--   $|\beta|\le 1/(qQ)$, $1\le q\le Q$, $x>0$, $1\le U$ and
--   $2\cdot 10^6\le V\le x/U$, the Type II sum satisfies the explicit bound
--   $$
--   \begin{aligned}
--   \|\mathrm{II}(\alpha,x,U,V)\| \le {}&
--   4\sqrt{\kappa_1(x,U,V)}\Bigg(
--   \sqrt{\frac{x^2}{8q}+qx}\,\frac23
--   \Big(\log\frac{x}{U}\sqrt{\log\frac{x}{U}}-\log V\sqrt{\log V}\Big)\\
--   &\qquad+\frac{\sqrt2\,x\,\big(\sqrt{\log V}+1/\sqrt{\log V}\big)}{\sqrt V}
--   +\sqrt x\,\sqrt{\log(x/U)}\,\sqrt{x/U}\Bigg)\\
--   &+\frac{8\cdot1.4262\,x\,\sqrt{\kappa_1(x,U,V)\,(1/2+1/U)}}{\sqrt V}.
--   \end{aligned}
--   $$
--   This is the general-parameter form of Helfgott (6.39), obtained from the large-sieve
--   Type II top-level estimate with $\rho=1$ on the whole range $[V,x/U]$.
--
--   The a2 book node is reduced to this statement by specialising $x=T^3$, $Q=Q_2(T)$,
--   $U=U_2(T)$, $V=V_2(T)$ and applying the numerical estimates for $T\ge6\cdot10^6$;
--   that reduction is proved in the parent.  The present node isolates the analytic
--   large-sieve input.  It assumes the Platt verification and the Ramaré–Möbius bound
--   through `Fact` instances.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/TypeIITotalGen.lean`,
--   theorem `typeII_639` (Helfgott, equation (6.39)).
-- source:
--   https://github.com/calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/TypeIITotalGen.lean, theorem typeII_639 (Helfgott 6.39)

import Mathlib
import Definitions.hex_1c.hex_ea.Def_TG29c1
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Definitions.hex_60.hex_36.Def_TG10_TypeI
import Definitions.hex_3d.hex_61.Def_TG2_Circle
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

theorem typeII_639_book {α x Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hqQ : (q : ℝ) ≤ Q) (hx : 0 < x)
    {U V : ℕ} (hU : 1 ≤ U) (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U) :
    ‖typeII α x U V‖ ≤
      4 * (√(kap1 x U V) * (√(x ^ 2 / (8 * q) + q * x) * (2 / 3 *
        (Real.log (x / U) * √(Real.log (x / U)) - Real.log V * √(Real.log V))) +
        √2 * x * (√(Real.log V) + 1 / √(Real.log V)) / √V +
        √x * √(Real.log (x / U)) * √(x / U))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by sorry

end TernaryGoldbach.MinorArcs
