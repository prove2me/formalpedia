-- Prove2me | Theorems.hex_ea.hex_c7.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1435_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1435_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:36:04.293514+00:00
-- url     : https://prove2.me/theorems/eac738b0-d671-4068-9de4-ea86b5adebc7
-- title:
--   Hlawka rectangular localization block 3 on [2197/512,4395/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1435_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2197/512 : ℝ) ≤ p) (hpb : p ≤ (4395/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (79202277/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3691/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11349/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62903/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(473/800 : ℝ) else (40241/50000 : ℝ) ≤ X j i ∧ X j i ≤ (84707/100000 : ℝ) := by sorry
