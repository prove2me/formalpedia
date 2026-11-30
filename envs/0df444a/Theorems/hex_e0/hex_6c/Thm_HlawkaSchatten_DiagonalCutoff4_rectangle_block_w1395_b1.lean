-- Prove2me | Theorems.hex_e0.hex_6c.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1395_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1395_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:28:44.597717+00:00
-- url     : https://prove2.me/theorems/e06c1af8-32e6-478a-a877-73d02ba9aca5
-- title:
--   Hlawka rectangular localization block 2 on [2177/512,4355/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1395_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2177/512 : ℝ) ≤ p) (hpb : p ≤ (4355/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (627283/400000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15909/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5089/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (352/3125 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (1843/12500 : ℝ)*pair X i i := by sorry
