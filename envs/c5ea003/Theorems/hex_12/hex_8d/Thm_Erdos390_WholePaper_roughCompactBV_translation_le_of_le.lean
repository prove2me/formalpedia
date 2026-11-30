-- Prove2me | Theorems.hex_12.hex_8d.Thm_Erdos390_WholePaper_roughCompactBV_translation_le_of_le
-- name    : Erdos390.WholePaper.roughCompactBV_translation_le_of_le
-- status  : Proved
-- author  : @doctosil
-- created : 2026-09-17T16:57:51.686582+00:00
-- url     : https://prove2.me/theorems/128db06a-a888-432f-a521-2508fd33218f
-- title:
--   Ordered compact bounded-variation translation estimate
-- statement:
--   Let $f:\mathbb R\to\mathbb R$ have total variation at most $2$ on $[-5,5]$. For $0\le a\le b\le5$,
--   $$\int_0^5|f(a-v)-f(b-v)|\,dv\le2(b-a).$$
--   Only variation on the compact interval is needed. The estimate provides the translation input for the Saias correction analysis.
-- source:
--   https://github.com/ShouqiaoW/erdos/blob/61325b10bbdc29f4fb5e0618b414b9f2189333ad/390/lean/Erdos390/WholePaper/RoughCompactBVTranslation.lean#L34-L239

import Definitions.hex_9b.hex_42.Def_erdos390_remaining_analytic_propositions_008
import Mathlib
import Definitions.hex_76.hex_96.Def_erdos390_source_bank_interface
import Definitions.hex_5d.hex_4e.Def_erdos390_dickman_step_function
import Theorems.hex_39.hex_e2.Thm_MediumPNT
import Definitions.hex_75.hex_e8.Def_erdos390_analytic_foundations_001
import Theorems.hex_b9.hex_e5.Thm_Erdos390_Full_DickmanBasic_kernel_product_bound
import Theorems.hex_ea.hex_3f.Thm_Erdos390_Full_DickmanBasic_rho_pos_on_zero_five
import Theorems.hex_ee.hex_53.Thm_Erdos390_Full_DickmanBasic_kernel_secondDerivative_first_bound

theorem Erdos390.WholePaper.roughCompactBV_translation_le_of_le : Erdos390.RemainingAnalyticGoal008_019 := by sorry
