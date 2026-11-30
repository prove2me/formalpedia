-- Prove2me | Theorems.hex_e1.hex_07.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1527_b0
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1527_b0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:09:50.176121+00:00
-- url     : https://prove2.me/theorems/e1077d13-8fa6-425c-b30c-ef34ab393341
-- title:
--   Hlawka rectangular localization block 1 on [4549/1024,4551/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1527_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4549/1024 : ℝ) ≤ p) (hpb : p ≤ (4551/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82289341/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (10551/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7971/50000 : ℝ)*pair X i i := by sorry
