-- Prove2me | Theorems.hex_e7.hex_1b.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1548_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1548_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:13:14.824624+00:00
-- url     : https://prove2.me/theorems/e71b61e3-9a8f-471f-baee-a5000c36f64f
-- title:
--   Hlawka rectangular localization block 2 on [4591/1024,4593/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1548_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4591/1024 : ℝ) ≤ p) (hpb : p ≤ (4593/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (83130633/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7937/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10689/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11047/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i := by sorry
