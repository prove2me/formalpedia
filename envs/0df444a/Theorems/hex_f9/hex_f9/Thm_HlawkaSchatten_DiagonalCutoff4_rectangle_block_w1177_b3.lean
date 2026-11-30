-- Prove2me | Theorems.hex_f9.hex_f9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1177_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1177_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:47:35.183799+00:00
-- url     : https://prove2.me/theorems/f9f9d7c9-c906-422a-8bbd-01f153cbdf91
-- title:
--   Hlawka rectangular localization block 4 on [8369/2048,4185/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1177_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8369/2048 : ℝ) ≤ p) (hpb : p ≤ (4185/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (75078529/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14069/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11399/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(15559/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(29663/50000 : ℝ) else (15983/20000 : ℝ) ≤ X j i ∧ X j i ≤ (41601/50000 : ℝ) := by sorry
