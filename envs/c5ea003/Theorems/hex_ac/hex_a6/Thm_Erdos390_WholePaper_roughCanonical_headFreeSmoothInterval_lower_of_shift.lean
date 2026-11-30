-- Prove2me | Theorems.hex_ac.hex_a6.Thm_Erdos390_WholePaper_roughCanonical_headFreeSmoothInterval_lower_of_shift
-- name    : Erdos390.WholePaper.roughCanonical_headFreeSmoothInterval_lower_of_shift
-- status  : Proved
-- author  : @doctosil
-- created : 2026-09-17T16:57:33.274116+00:00
-- url     : https://prove2.me/theorems/aca6217f-bd9c-47aa-a77e-bfcfd98d44e9
-- title:
--   Head-free smooth interval lower bound from divisor shifts
-- statement:
--   Fix $W$, $K>0$, and a natural threshold $Y_0$. Let $P_W$ and $d_W$ denote the rough-head modulus and density. Assume that for every $z\ge Y_0$, positive divisor $d\mid P_W$, $d\le X$ and $\log X\le5\log z$,
--   $$|\Psi(\lfloor X/d\rfloor,z)-\Psi(X,z)/d|\le KX/(d\log z)+3.$$
--   For natural endpoints with $Y_0\le y$, $W\le y$, $y\ge2$, $P_W\le A\le B$ and $\log B\le5\log y$, let $S(A,B;y)$ be the smooth interval and $S_W^*(A,B;y)$ its head-free subset. Then
--   $$|S_W^*(A,B;y)|\ge d_W|S(A,B;y)|-P_W\left(\frac{K(A+B)}{\log y}+6\right).$$
--   This makes the loss in the finite Möbius removal of head primes explicit.
-- source:
--   https://github.com/ShouqiaoW/erdos/blob/61325b10bbdc29f4fb5e0618b414b9f2189333ad/390/lean/Erdos390/WholePaper/BankPaperCanonicalRawBroadSurplusAsymptotic.lean#L365-L472

import Definitions.hex_9b.hex_42.Def_erdos390_remaining_analytic_propositions_008
import Mathlib
import Definitions.hex_76.hex_96.Def_erdos390_source_bank_interface
import Definitions.hex_5d.hex_4e.Def_erdos390_dickman_step_function
import Theorems.hex_39.hex_e2.Thm_MediumPNT
import Definitions.hex_75.hex_e8.Def_erdos390_analytic_foundations_001
import Theorems.hex_b9.hex_e5.Thm_Erdos390_Full_DickmanBasic_kernel_product_bound
import Theorems.hex_ea.hex_3f.Thm_Erdos390_Full_DickmanBasic_rho_pos_on_zero_five
import Theorems.hex_ee.hex_53.Thm_Erdos390_Full_DickmanBasic_kernel_secondDerivative_first_bound
import Definitions.hex_c5.hex_90.Def_erdos390_analytic_foundations_006

theorem Erdos390.WholePaper.roughCanonical_headFreeSmoothInterval_lower_of_shift : Erdos390.RemainingAnalyticGoal008_018 := by sorry
