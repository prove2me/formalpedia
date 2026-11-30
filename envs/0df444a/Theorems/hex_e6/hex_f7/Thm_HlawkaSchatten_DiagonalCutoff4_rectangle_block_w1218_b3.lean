-- Prove2me | Theorems.hex_e6.hex_f7.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1218_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1218_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:04:13.916653+00:00
-- url     : https://prove2.me/theorems/e6f7cfbd-2faf-4cd6-af80-5a45159ab0a9
-- title:
--   Hlawka rectangular localization block 4 on [4205/1024,8411/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1218_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4205/1024 : ℝ) ≤ p) (hpb : p ≤ (8411/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150958703/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14091/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (229/2000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(31121/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(29679/50000 : ℝ) else (40019/50000 : ℝ) ≤ X j i ∧ X j i ≤ (83293/100000 : ℝ) := by sorry
