-- Prove2me | Theorems.hex_ee.hex_33.Thm_Helfgott_typeII_a2_real_book
-- name    : Helfgott.typeII_a2_real_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-13T14:18:47.720369+00:00
-- url     : https://prove2.me/theorems/ee33cc68-0749-5d87-a229-7ac220a0fc23
-- title:
--   Case (a2): real-frequency Type II bound $\|S_{II}\|\le 1.413 L\sqrt L\,T^{5/2}$
-- statement:
--   Second choice $U=U_2(T)=\lfloor 1225T\rfloor$, $V=V_2(T)=\lfloor T/3\rfloor$, $T=x^{1/3}$. In case (a2), $x/16U<q\le Q_0=T^2/349$, the Type II real-frequency sum satisfies $\|S_{II}\|\le 1.413\,L\sqrt L\,T^{5/2}$, $L=\log T$. This is the real-$\alpha$ version of `etaTwo_second_case_typeII_a2_book`; the circle/real lift is handled by `typeII_circle_eq_book`. Internally it follows from the (6.39) bound plus the numeric upgrade of the three tail terms (square-root head, log-head, $x/\sqrt V$ term).
-- source:
--   Helfgott arXiv:1501.05438 Sec. 6.3.2 eq. (6.39); calr3/ternary-goldbach MinorArcs/SecondTypeIIb.lean `typeII_a2`

import Mathlib
import Definitions.hex_57.hex_12.Def_Helfgott_SecondParams
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2
open Real
open scoped BigOperators

namespace Helfgott

theorem typeII_a2_real_book (T z δ : ℝ) (a : ℤ) (q : ℕ) (β : ℝ)
    (hT : T = z ^ (1 / 3 : ℝ)) (hz : 2.16e20 ≤ z)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : 2 * β = (a : ℝ) / (q : ℝ) + δ / z)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hqa : z ^ (1 / 3 : ℝ) / 6 < (q : ℝ))
    (h16 : z / (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ) < 16 * (q : ℝ)) :
    ‖typeIIbook β z (TernaryGoldbach.MinorArcs.U2 T) (TernaryGoldbach.MinorArcs.V2 T)‖ ≤
      1.413 * (Real.log T * √(Real.log T)) * (T ^ 2 * √T) := by sorry

end Helfgott
