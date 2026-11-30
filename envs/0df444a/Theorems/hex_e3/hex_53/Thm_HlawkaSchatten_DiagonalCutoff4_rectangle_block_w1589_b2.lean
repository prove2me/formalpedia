-- Prove2me | Theorems.hex_e3.hex_53.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1589_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1589_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T23:54:25.91754+00:00
-- url     : https://prove2.me/theorems/e353703a-c52f-4fc0-a935-bed9716a2a14
-- title:
--   Hlawka rectangular localization block 3 on [4673/1024,4675/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1589_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4673/1024 : ℝ) ≤ p) (hpb : p ≤ (4675/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (169557303/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15483/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11181/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(63863/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(58993/100000 : ℝ) else (20277/25000 : ℝ) ≤ X j i ∧ X j i ≤ (43241/50000 : ℝ) := by sorry
