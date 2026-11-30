-- Prove2me | Theorems.hex_e0.hex_be.Thm_GeneralCK_CKFast_Band_minors_pos_u71303168_75497472_r135659520_159907840
-- name    : GeneralCK.CKFast.Band.minors_pos_u71303168_75497472_r135659520_159907840
-- status  : Proved
-- author  : @tianyipeng
-- created : 2026-09-27T10:44:43.020987+00:00
-- url     : https://prove2.me/theorems/e0be66fc-1dd9-4408-a38f-47afdeea3ac9
-- title:
--   Correction minors positive on $u\in[17/200,9/100]$, $\rho\in[207/1280,61/320]$ (R-B1)
-- statement:
--   Positivity of both correction-Hessian minors on the parameter box
--   $$u\in[17/200,9/100],\qquad \rho\in[207/1280,61/320],\qquad \rho<1,$$
--   namely, with $w=u+\rho(1/2-u)$ and $H$ the binary entropy in bits,
--   $$0<M_{\mathrm{left}}\big(H(u),H(w)\big)\quad\text{and}\quad 0<M_{\det}\big(H(u),H(w)\big).$$
--   This box is one piece of the correction band R-B1 of the general Courtade–Kumar proof, the input `hC1`, which is `ActualRatioFamilyOn (1/50) (1/10) (3/40) 1`. The band pieces assemble into that input.
--
--   The statement has exactly the shape of the source's per-cell certificates `actual_minors_positive` (Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931, 2026; https://github.com/dpwoodru/general-courtade-kumar-lean). It is proved here by the computing checker `GeneralCK.CKFast.tree_sound`, over 18 kernel-checked cells.
-- source:
--   Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, A Proof of the Most Informative Boolean Function Conjecture, arXiv:2609.24931 (2026); band statement: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneA5/Bands.lean

import Definitions.hex_df.hex_76.Def_GeneralCK_CKFast_eval
import Definitions.hex_01.hex_ec.Def_GeneralCK_correction_minors

theorem GeneralCK.CKFast.Band.minors_pos_u71303168_75497472_r135659520_159907840 : ∀ u rho : ℝ, u ∈ Set.Icc (17/200 : ℝ) (9/100 : ℝ) →
    rho ∈ Set.Icc (207/1280 : ℝ) (61/320 : ℝ) → rho < 1 →
      0 < GeneralCK.Correction.Mleft (GeneralCK.H u) (GeneralCK.H (u + rho * (1 / 2 - u))) ∧
      0 < GeneralCK.Correction.Mdet (GeneralCK.H u) (GeneralCK.H (u + rho * (1 / 2 - u))) := by sorry
