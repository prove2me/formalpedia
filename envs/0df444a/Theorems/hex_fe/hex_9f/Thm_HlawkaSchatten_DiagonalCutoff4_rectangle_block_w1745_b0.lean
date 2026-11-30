-- Prove2me | Theorems.hex_fe.hex_9f.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1745_b0
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1745_b0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:56:35.718127+00:00
-- url     : https://prove2.me/theorems/fe9fc867-fdbc-4711-b5dd-854cae3d411d
-- title:
--   Hlawka rectangular localization block 1 on [5679/1024,5695/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1745_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5679/1024 : ℝ) ≤ p) (hpb : p ≤ (5695/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (210930053/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2243/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (723/4000 : ℝ)*pair X i i := by sorry
