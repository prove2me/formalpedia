-- Prove2me | Theorems.hex_f0.hex_db.Thm_Helfgott_cor_9_3_3_char_book
-- name    : Helfgott.cor_9_3_3_char_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-10T10:13:46.33496+00:00
-- url     : https://prove2.me/theorems/f0db3474-976e-5ffb-a829-e706e1ec7367
-- statement:
--   [H, Cor 9.3.3]（$q\ge2$ 支，含显式常数）：令 $\eta(u)=\int_0^\infty \eta_2(u/w)\varphi(w)\,dw/w$（$\eta_2(t)=4\max(\log 2-|\log 2t|,0)$，$\varphi(t)=t^2e^{-t^2/2}$），$x\ge4$，$\chi$ 为模 $q\ge2$ 的原特征，假设 GRH 在高度 $T_0\ge\max(10\pi|\delta|,50)$ 内对 $L(s,\chi)$ 成立，则 $$\left|\sum_n \Lambda(n)\chi(n)\,e(\delta n/x)\,\eta(n/x)\right|\le \mathrm{err933New}(q,T_0,\delta,x)\,x,$$ 其中 $\mathrm{err933New}=E_{2,b}+1.37259\,E_{1,b}/\sqrt x+1.92182\,E_{0,b}/x+2.74517\,V_b/(2\pi x\sqrt x)$（Jensen 窗常数，$[H,$ §9.6$]$）。本节点为原 `cor_9_3_3_char_regulator` / `cor_9_3_3_char_new_book`（漏 GRH 假设，等价于完全 GRH，不可证）的替换节点，$\eta$ 由 $[H,$ Prop 9.3.2$]$ 经 $\eta_2$ 平均（9.59）得到。

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_9c.hex_88.Def_Helfgott_GRH
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError
open MeasureTheory FourierTransform
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MajorArcs

namespace Helfgott

theorem cor_9_3_3_char_book {x : ℝ} (hx : (4 : ℝ) ≤ x) (δ : ℝ) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T0 : ℝ}
    (hT0 : max (10 * π * |δ|) 50 ≤ T0) (hG : GRHUpTo χ T0) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / x) : ℝ) : ℂ))
        ((δ / x : ℝ) : AddCircle (1 : ℝ))‖ ≤ err933New q T0 δ x * x := by
  sorry

end Helfgott
