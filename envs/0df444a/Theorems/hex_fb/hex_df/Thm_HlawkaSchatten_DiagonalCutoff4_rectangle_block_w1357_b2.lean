-- Prove2me | Theorems.hex_fb.hex_df.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1357_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1357_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:00:24.128228+00:00
-- url     : https://prove2.me/theorems/fbdfe1d4-4d90-412d-82dd-0a0ff1266678
-- title:
--   Hlawka rectangular localization block 3 on [1079/256,4317/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1357_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (1079/256 : ℝ) ≤ p) (hpb : p ≤ (4317/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (155319977/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3681/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11177/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2237/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3679/25000 : ℝ)*pair X i i := by sorry
