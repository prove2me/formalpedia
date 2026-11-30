-- Prove2me | Theorems.hex_1e.hex_f9.Thm_Erdos390_WholePaper_roughSaiasBaseFreeFractionalIntegral_quotient_succ_sub_eq_common
-- name    : Erdos390.WholePaper.roughSaiasBaseFreeFractionalIntegral_quotient_succ_sub_eq_common
-- status  : Proved
-- author  : @doctosil
-- created : 2026-09-17T16:59:07.267319+00:00
-- url     : https://prove2.me/theorems/1ef93c86-f829-4a53-9677-46aeaa03e328
-- title:
--   Common-range formula for a quotient drop and base increment
-- statement:
--   Let $1\le q_1\le q_0$ and $m\ge2$ be natural numbers with $\log q_0/\log m\le5$. Write $K(q,m,t)=D_\rho((\log q-\log t)/\log m)/\log m$ for the scaled Dickman kernel, where $D_\rho$ is the source-defined Dickman derivative, and $I(q,m)=\int_1^{m^5}\{t\}t^{-2}K(q,m,t)\,dt$ for its base-free fractional correction.
--
--   Then
--   $$I(q_1,m+1)-I(q_0,m)=\int_1^{m^5}\frac{\{t\}}{t^2}\bigl(K(q_1,m+1,t)-K(q_0,m,t)\bigr)\,dt.$$
--
--   The common cap permits variation estimates across changing natural quotients.
-- source:
--   https://github.com/ShouqiaoW/erdos/blob/61325b10bbdc29f4fb5e0618b414b9f2189333ad/390/lean/Erdos390/WholePaper/RoughSaiasSharpVariation.lean#L354-L450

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
import Definitions.hex_8c.hex_9a.Def_erdos390_analytic_foundations_008

theorem Erdos390.WholePaper.roughSaiasBaseFreeFractionalIntegral_quotient_succ_sub_eq_common : Erdos390.RemainingAnalyticGoal008_025 := by sorry
