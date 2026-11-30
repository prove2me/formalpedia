-- Prove2me | Theorems.hex_df.hex_8a.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1525_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1525_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:09:21.238423+00:00
-- url     : https://prove2.me/theorems/df8a38cf-e2d1-4bfb-81d5-1930115a0dfa
-- title:
--   Hlawka rectangular localization block 3 on [4545/1024,4547/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1525_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (164418641/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3871/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2193/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(63757/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(58689/100000 : ℝ) else (40229/50000 : ℝ) ≤ X j i ∧ X j i ≤ (17217/20000 : ℝ) := by sorry
