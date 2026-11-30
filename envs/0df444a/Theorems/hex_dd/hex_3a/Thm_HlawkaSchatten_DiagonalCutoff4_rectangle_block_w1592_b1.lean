-- Prove2me | Theorems.hex_dd.hex_3a.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1592_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1592_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T23:54:47.44393+00:00
-- url     : https://prove2.me/theorems/dd3ab4ab-a5ac-40e3-8930-90072fe1db30
-- title:
--   Hlawka rectangular localization block 2 on [4683/1024,4687/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1592_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4683/1024 : ℝ) ≤ p) (hpb : p ≤ (4687/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (169960057/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (518/3125 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5063/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (10311/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (1637/10000 : ℝ)*pair X i i := by sorry
