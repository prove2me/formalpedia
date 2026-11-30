-- Prove2me | Theorems.hex_e2.hex_5c.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1073_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1073_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:11:42.596539+00:00
-- url     : https://prove2.me/theorems/e25cc4db-bc1a-428e-9e43-64e9fc391892
-- title:
--   Hlawka rectangular localization block 2 on [8265/2048,4133/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1073_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8265/2048 : ℝ) ≤ p) (hpb : p ≤ (4133/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148129231/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8359/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (4373/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1121/10000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14061/100000 : ℝ)*pair X i i := by sorry
