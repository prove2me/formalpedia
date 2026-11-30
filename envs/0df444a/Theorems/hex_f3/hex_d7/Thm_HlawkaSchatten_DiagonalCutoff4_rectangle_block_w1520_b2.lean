-- Prove2me | Theorems.hex_f3.hex_d7.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1520_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1520_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:05:18.928999+00:00
-- url     : https://prove2.me/theorems/f3d706d4-eb88-40b3-a3a3-6e044fb114d2
-- title:
--   Hlawka rectangular localization block 3 on [4535/1024,4537/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1520_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4535/1024 : ℝ) ≤ p) (hpb : p ≤ (4537/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (164018697/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3871/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5473/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(51/80 : ℝ) ≤ X j i ∧ X j i ≤ -(11733/20000 : ℝ) else (16081/20000 : ℝ) ≤ X j i ∧ X j i ≤ (86053/100000 : ℝ) := by sorry
