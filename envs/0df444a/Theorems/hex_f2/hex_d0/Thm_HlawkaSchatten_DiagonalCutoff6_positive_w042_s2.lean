-- Prove2me | Theorems.hex_f2.hex_d0.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w042_s2
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w042_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:52:10.429435+00:00
-- url     : https://prove2.me/theorems/f2d0fb03-d195-480f-9d44-d770d20fa993
-- title:
--   Symmetric Hlawka tail refinement 3 on [55/8, 221/32]
-- statement:
--   Let $p\in[55/8,221/32]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=268667/100000$, $A=146973/100000$, and $d=8523/10000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(1247/6250)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(18011/100000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w042_s2 (p : ℝ) (hpa : (55/8 : ℝ) ≤ p) (hpb : p ≤ (221/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (268667/100000 : ℝ) (146973/100000 : ℝ) (8523/10000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1247/6250 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (18011/100000 : ℝ)*pair X i i := by sorry
