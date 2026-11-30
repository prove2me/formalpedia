-- Prove2me | Theorems.hex_f7.hex_d4.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1766_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1766_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T01:04:38.513021+00:00
-- url     : https://prove2.me/theorems/f7d48269-c199-4982-9167-2e6bdcd1e101
-- title:
--   Hlawka rectangular localization block 2 on [6015/1024,6031/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1766_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (6015/1024 : ℝ) ≤ p) (hpb : p ≤ (6031/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (11252043/5000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4417/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (4607/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(69231/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(58891/100000 : ℝ) else (82447/100000 : ℝ) ≤ X j i ∧ X j i ≤ (93187/100000 : ℝ) := by sorry
