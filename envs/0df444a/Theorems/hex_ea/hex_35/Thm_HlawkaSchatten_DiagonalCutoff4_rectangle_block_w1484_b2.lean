-- Prove2me | Theorems.hex_ea.hex_35.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1484_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1484_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:49:23.358982+00:00
-- url     : https://prove2.me/theorems/ea355936-b4b8-4086-ae36-67ce4bf9336d
-- title:
--   Hlawka rectangular localization block 3 on [4463/1024,4465/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1484_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4463/1024 : ℝ) ≤ p) (hpb : p ≤ (4465/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (80572949/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7739/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5401/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(31853/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(1828/3125 : ℝ) else (80013/100000 : ℝ) ≤ X j i ∧ X j i ≤ (4291/5000 : ℝ) := by sorry
