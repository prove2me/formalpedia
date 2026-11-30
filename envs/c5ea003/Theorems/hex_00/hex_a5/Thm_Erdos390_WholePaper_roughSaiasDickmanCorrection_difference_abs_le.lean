-- Prove2me | Theorems.hex_00.hex_a5.Thm_Erdos390_WholePaper_roughSaiasDickmanCorrection_difference_abs_le
-- name    : Erdos390.WholePaper.roughSaiasDickmanCorrection_difference_abs_le
-- status  : Proved
-- author  : @doctosil
-- created : 2026-09-17T16:59:32.539709+00:00
-- url     : https://prove2.me/theorems/00a55a17-4ded-4491-a47b-f2ff865b167e
-- title:
--   Endpoint variation bound for the Saias–Dickman correction
-- statement:
--   Assume the source's compact bounded-variation translation principle. For natural $0<A\le B$, $y\ge2$, and $u(B,y)=\log B/\log y\le5$, let $E(X,y)$ denote the source's Saias–Dickman correction. Then
--   $$|E(B,y)-E(A,y)|\le\frac{5(B-A)}{\log y}.$$
--   This turns the compact translation estimate into an interval error bound for the correction term.
-- source:
--   https://github.com/ShouqiaoW/erdos/blob/61325b10bbdc29f4fb5e0618b414b9f2189333ad/390/lean/Erdos390/WholePaper/RoughSaiasNormalization.lean#L735-L838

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

theorem Erdos390.WholePaper.roughSaiasDickmanCorrection_difference_abs_le : Erdos390.RemainingAnalyticGoal008_026 := by sorry
