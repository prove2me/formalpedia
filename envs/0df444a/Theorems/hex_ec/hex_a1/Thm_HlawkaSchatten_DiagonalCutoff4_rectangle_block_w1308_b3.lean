-- Prove2me | Theorems.hex_ec.hex_a1.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1308_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1308_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:27:25.730696+00:00
-- url     : https://prove2.me/theorems/eca1ea3d-d9d7-4abf-88a7-c443294d12ef
-- title:
--   Hlawka rectangular localization block 4 on [4267/1024,1067/256]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1308_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4267/1024 : ℝ) ≤ p) (hpb : p ≤ (1067/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153390473/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14683/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2767/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(15711/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(14719/25000 : ℝ) else (79753/100000 : ℝ) ≤ X j i ∧ X j i ≤ (42109/50000 : ℝ) := by sorry
