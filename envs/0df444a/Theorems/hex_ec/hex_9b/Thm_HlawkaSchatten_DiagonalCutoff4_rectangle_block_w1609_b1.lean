-- Prove2me | Theorems.hex_ec.hex_9b.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1609_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1609_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:04:09.812932+00:00
-- url     : https://prove2.me/theorems/ec9ba49a-5ff5-4164-9f6e-696bef8fa24c
-- title:
--   Hlawka rectangular localization block 2 on [4751/1024,4755/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1609_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4751/1024 : ℝ) ≤ p) (hpb : p ≤ (4755/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (34541057/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8249/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10289/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (10429/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (16343/100000 : ℝ)*pair X i i := by sorry
