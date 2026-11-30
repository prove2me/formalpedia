-- Prove2me | Theorems.hex_ea.hex_80.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w019_s5
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w019_s5
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:44:00.356791+00:00
-- url     : https://prove2.me/theorems/ea809cb2-3c52-4282-8a9e-40629f95ff2d
-- title:
--   Symmetric Hlawka tail refinement 6 on [403/64, 101/16]
-- statement:
--   Let $p\in[403/64,101/16]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=243353/100000$, $A=37623/25000$, and $d=83989/100000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(17253/100000)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(17253/100000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w019_s5 (p : ℝ) (hpa : (403/64 : ℝ) ≤ p) (hpb : p ≤ (101/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (243353/100000 : ℝ) (37623/25000 : ℝ) (83989/100000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (17253/100000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (17253/100000 : ℝ)*pair X i i := by sorry
