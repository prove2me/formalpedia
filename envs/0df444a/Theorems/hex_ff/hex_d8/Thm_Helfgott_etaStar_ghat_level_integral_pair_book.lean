-- Prove2me | Theorems.hex_ff.hex_d8.Thm_Helfgott_etaStar_ghat_level_integral_pair_book
-- name    : Helfgott.etaStar_ghat_level_integral_pair_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T16:24:21.752909+00:00
-- url     : https://prove2.me/theorems/ffd8dc17-bc96-5a08-a285-2c15663f7cc5
-- title:
--   The two integral bounds behind the level envelope, separately
-- statement:
--   The two integral bounds used in the level envelope, stated separately so they may be applied with different coefficients. For $0<w_0\le 1$ and $\varphi(w)=w^2e^{-w^2/2}$:
--   $$\int_{w_0}^{\infty}\max(1,1/w)\,\varphi(w)\,dw\ \le\ 1.398 ,\qquad 17\int_0^{w_0}\varphi(w)\,dw\ \le\ 17\,\frac{w_0^3}{3}.$$
--   The first is the sharp tail average: on $(w_0,1]$ the weight is $w e^{-w^2/2}$, on $(1,\infty)$ it is $\varphi$ itself, and the total is bounded by $1-e^{-1/2}+e^{-1/2}+\sqrt{2\pi}/2-\int_0^1e^{-w^2/2}<1.398$; the second is the elementary $\varphi\le w^2$. With $w_0=670/n$ these two constants produce the $1.398\max(g_y(n),h(y))+17(670/n)^3/3$ shape of the level envelope.
-- source:
--   calr3/ternary-goldbach, MinorArcs/PhiIntegrals.lean (integral_max_inv_phi_le, integral_phi_Ioo_le)

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaStar_ghat_level_integral_pair_book (w₀ : ℝ) (hw₀ : 0 < w₀) (hw₀1 : w₀ ≤ 1) :
    (∫ w in Set.Ici w₀, max 1 (1 / w) * phi w) ≤ 1.398 ∧
      17 * ∫ w in Set.Ioo 0 w₀, phi w ≤ 17 * w₀ ^ 3 / 3 := by sorry

end Helfgott
