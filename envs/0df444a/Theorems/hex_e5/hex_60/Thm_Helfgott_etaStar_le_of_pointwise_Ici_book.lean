-- Prove2me | Theorems.hex_e5.hex_60.Thm_Helfgott_etaStar_le_of_pointwise_Ici_book
-- name    : Helfgott.etaStar_le_of_pointwise_Ici_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T16:20:12.167477+00:00
-- url     : https://prove2.me/theorems/e56029d1-2f87-574b-801c-46eba104323c
-- title:
--   eta-star bound from a pointwise bound on a tail of scales
-- statement:
--   Splitting the Mellin average at $w_0$: for $x>0$, $w_0>0$ and $\alpha$ on the circle, suppose a function $G$ bounds the eta-two sums at all large scales, $\|S_{\eta_2}(\alpha,w\cdot x/49)\|\le G(w)\,(w\cdot x/49)$ for every $w\ge w_0$, and that $G\varphi$ is integrable on $[w_0,\infty)$. Then
--   $$\|S_{\eta_*}(\alpha,x)\|\ \le\ \frac{x}{49}\left(\int_{w_0}^{\infty}G(w)\varphi(w)\,dw\ +\ 17\int_0^{w_0}\varphi(w)\,dw\right),$$
--   with $\varphi(w)=w^2e^{-w^2/2}$. On the small scales $w<w_0$ only the trivial bound $\|S_{\eta_2}\|\le 17z$ is used, while on $w\ge w_0$ the given level information enters; this is the general form of the triangle-inequality step (11.9) that converts level-wise data into a bound for the eta-star sum.
-- source:
--   calr3/ternary-goldbach, MinorArcs/LinftyLevels.lean (norm_S_etaStar_le_of_pointwise_Ici)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaStar_le_of_pointwise_Ici_book (x w₀ : ℝ) (G : ℝ → ℝ) (α : AddCircle (1 : ℝ))
    (hx : 0 < x) (hw₀ : 0 < w₀)
    (hpw : ∀ w ∈ Set.Ici w₀,
      ‖coordinatedExpSum etaTwo (w * (x / 49)) α‖ ≤ G w * (w * (x / 49)))
    (hGi : IntegrableOn (fun w => G w * phi w) (Set.Ici w₀)) :
    ‖coordinatedExpSum etaStar x α‖
      ≤ (x / 49) * ((∫ w in Set.Ici w₀, G w * phi w) + 17 * ∫ w in Set.Ioo 0 w₀, phi w) := by sorry

end Helfgott
