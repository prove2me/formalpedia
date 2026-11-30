-- Prove2me | Theorems.hex_fd.hex_b6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1751_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1751_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:58:55.958755+00:00
-- url     : https://prove2.me/theorems/fdb6623e-5732-42a1-8eb5-625f662b57f4
-- title:
--   Hlawka rectangular localization block 2 on [5775/1024,5791/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1751_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5775/1024 : ℝ) ≤ p) (hpb : p ≤ (5791/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (42989923/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (17957/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2263/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(17233/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(58161/100000 : ℝ) else (10203/12500 : ℝ) ≤ X j i ∧ X j i ≤ (46459/50000 : ℝ) := by sorry
