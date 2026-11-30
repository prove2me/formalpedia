-- Prove2me | Theorems.hex_f8.hex_98.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1291_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1291_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:53:43.612484+00:00
-- url     : https://prove2.me/theorems/f898128a-3a71-4675-a41c-1abb61cf1e2a
-- title:
--   Hlawka rectangular localization block 4 on [2125/512,4251/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1291_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2125/512 : ℝ) ≤ p) (hpb : p ≤ (4251/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (76361297/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14671/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (441/4000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62839/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(58843/100000 : ℝ) else (1593/2000 : ℝ) ≤ X j i ∧ X j i ≤ (84151/100000 : ℝ) := by sorry
