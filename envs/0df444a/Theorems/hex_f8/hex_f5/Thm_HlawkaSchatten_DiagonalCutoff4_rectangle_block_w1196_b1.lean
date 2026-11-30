-- Prove2me | Theorems.hex_f8.hex_f5.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1196_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1196_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:56:48.188995+00:00
-- url     : https://prove2.me/theorems/f8f5445d-3961-465e-a4dc-a76144e1673d
-- title:
--   Hlawka rectangular localization block 2 on [2097/512,8389/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1196_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2097/512 : ℝ) ≤ p) (hpb : p ≤ (8389/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150528399/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16347/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2327/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (356/3125 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14111/100000 : ℝ)*pair X i i := by sorry
